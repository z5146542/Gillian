(** A block's permission beside the block: CSE's permission layer
    ([PermissionLayer.v], [Permission_Layer]).

    The state is the product of an exclusive level and a block
    ([prod_mm (ex_mm Val_Embedding_Nat) T]) with the product's actions and init
    replaced. The level is CompCert's permission as a number, held once per
    block: 0 [Nonempty], 1 [Readable], 2 [Writable], 3 [Freeable]. Every check
    is a threshold, so a level above 3 behaves as 3.

    The layer is a block over any block ([PermissionFree.v],
    [Permission_Stack_Block]), so the stack with the level is the stack without
    it applied to this layer ([Stacks.CC_Stack]).

    The actions:
    - a block action checks the level against its threshold (a load 1, a store
      2) and is handed to the block;
    - a validity query ([B.is_valid_pointer]) is the block's, and reads no level
      ([PermissionEntry.v]: [valid] is the block's);
    - [dropperm] lowers a level of at least 3 to its argument.

    A block action and [dropperm] decide from the state before they read their
    arguments: without the level they miss, whatever the arguments. So the empty
    state misses on every action, which is what lets the freeable layer above
    turn an action on a freed block into a use-after-free error.

    [free]'s test ([free_test]) reads the level first: without it [free] lacks
    the permission and whatever the block lacks; below 3 it is an error;
    otherwise the block decides. *)

open Gil_syntax
open Monadic
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module Subst = Gillian.Symbolic.Subst
module Recovery_tactic = Gillian.General.Recovery_tactic
module Combinators = Gillian.Combinators
module Fix = Combinators.Fix

(* [PermissionLayer.v] [lvl_nonempty] .. [lvl_freeable] *)
let lvl_nonempty = 0
let lvl_readable = 1
let lvl_writable = 2
let lvl_freeable = 3

module Make (B : Sigs.STACK_BLOCK) :
  Sigs.STACK_BLOCK
    with type t = Expr.t option * B.t
     and type subtree = B.subtree = struct
  type t = Expr.t option * B.t [@@deriving yojson]

  let pp fmt (lvl, blk) =
    Fmt.pf fmt "@[<v>PERM: %a@ %a@]"
      (Fmt.option ~none:(Fmt.any "NONE") Expr.pp)
      lvl B.pp blk

  type err_t =
    | Perm_missing of int
        (** a miss: no level held; the level the action needs ([PE_tree_miss],
            [PE_drop_miss]) *)
    | Perm_too_low of int
        (** an error: the level held is below the one the action needs *)
    | Drop_perm_args of Expr.t list
        (** an error: [dropperm]'s argument is not a level from 0 to 3 *)
    | Drop_perm_symbolic of Expr.t
        (** an abort: [dropperm]'s level is not a literal
            ([PS_drop_abort_level]) *)
    | Free_too_low
        (** an error: [free] on a block below level 3
            ([Permission_Stack_Block.B.refuse]) *)
    | Perm_not_held
        (** a miss: consuming the permission where none is held
            ([ex_consume_res] aborts); a folded predicate may hold it, which the
            matcher may unfold *)
    | Perm_consume_args of Expr.t list  (** an abort *)
    | Block of B.err_t
  [@@deriving show, yojson]

  let classify = function
    | Perm_missing _ | Perm_not_held -> Sigs.Miss
    | Perm_too_low _ | Drop_perm_args _ | Free_too_low -> Sigs.Error
    | Drop_perm_symbolic _ | Perm_consume_args _ -> Sigs.Abort
    | Block e -> B.classify e

  type action = Tree of B.action | Drop_perm

  let action_from_str = function
    | "dropperm" -> Some Drop_perm
    | s -> Option.map (fun a -> Tree a) (B.action_from_str s)

  let action_to_str = function
    | Drop_perm -> "dropperm"
    | Tree a -> B.action_to_str a

  let is_valid_pointer = function
    | Tree a -> B.is_valid_pointer a
    | Drop_perm -> false

  let list_actions () =
    (Drop_perm, [ "level" ], [])
    :: List.map (fun (a, ins, outs) -> (Tree a, ins, outs)) (B.list_actions ())

  type pred = Perm | Sub of B.pred [@@deriving yojson]

  let pred_from_str = function
    | "perm" -> Some Perm
    | s -> Option.map (fun p -> Sub p) (B.pred_from_str s)

  let pred_to_str = function
    | Perm -> "perm"
    | Sub p -> B.pred_to_str p

  let list_preds () =
    (Perm, [], [ "level" ])
    :: List.map (fun (p, ins, outs) -> (Sub p, ins, outs)) (B.list_preds ())

  let empty () : t = (None, B.empty ())

  (* [PermissionLayer.v] [threshold]: a load needs [Readable], a store
     [Writable]. The block's actions besides the validity queries are its load
     and its store. *)
  let threshold (a : B.action) =
    match B.action_to_str a with
    | "load" -> lvl_readable
    | "store" -> lvl_writable
    | s -> Fmt.failwith "PermLayer: no threshold for the block action %s" s

  let lift_block r =
    match r with
    | Ok x -> Ok x
    | Error e -> Error (Block e)

  (* The level check every access starts with: a miss without the level, an
     error below [th], otherwise [k]. Symbolically it branches on [e < th],
     publishing the comparison or its negation ([PS_tree_err], [PS_tree]); it
     is a test [--assume-level] cuts ([Cuts.level]). *)
  let with_level lvl th (k : unit -> ('a, err_t) DR.t) : ('a, err_t) DR.t =
    match lvl with
    | None -> DR.error (Perm_missing th)
    | Some e ->
        Cuts.branch ~flag:Cuts.level ~pass_is_then:false
          Expr.Infix.(e < Expr.int th)
          ~then_:(fun () -> DR.error (Perm_too_low th))
          ~else_:k

  let[@inline] execute_action action (lvl, blk) args =
    let open Delayed.Syntax in
    match action with
    | Tree a when B.is_valid_pointer a ->
        let+ r = B.execute_action a blk args in
        Result.map (fun (blk', outs) -> ((lvl, blk'), outs)) (lift_block r)
    | Tree a ->
        with_level lvl (threshold a) (fun () ->
            let+ r = B.execute_action a blk args in
            Result.map (fun (blk', outs) -> ((lvl, blk'), outs)) (lift_block r))
    | Drop_perm -> (
        (* [perm_step]'s [pa_drop_perm] case: the level first, then the
           argument, then the threshold *)
        match lvl with
        | None -> DR.error (Perm_missing lvl_freeable)
        | Some e -> (
            match args with
            | [ (Expr.Lit (Int q) as eq) ]
              when Z.leq Z.zero q && Z.leq q (Z.of_int lvl_freeable) ->
                Cuts.branch ~flag:Cuts.level ~pass_is_then:false
                  Expr.Infix.(e < Expr.int lvl_freeable)
                  ~then_:(fun () -> DR.error (Perm_too_low lvl_freeable))
                  ~else_:(fun () -> DR.ok ((Some eq, blk), []))
            | [ Expr.Lit _ ] -> DR.error (Drop_perm_args args)
            | [ q ] -> DR.error (Drop_perm_symbolic q)
            | _ -> DR.error (Drop_perm_args args)))

  let[@inline] consume pred (lvl, blk) ins =
    let open Delayed.Syntax in
    match pred with
    | Perm -> (
        (* [ex_consume_res]: the level comes back and the component is
           left empty; nothing to consume misses *)
        match (lvl, ins) with
        | _, _ :: _ -> DR.error (Perm_consume_args ins)
        | None, [] -> DR.error Perm_not_held
        | Some e, [] -> DR.ok ((None, blk), [ e ]))
    | Sub p ->
        let+ r = B.consume p blk ins in
        Result.map (fun (blk', outs) -> ((lvl, blk'), outs)) (lift_block r)

  let[@inline] produce pred (lvl, blk) insouts =
    let open Delayed.Syntax in
    let level_shaped = function
      | Expr.Lit (Int _) -> true
      | Expr.Lit _ | Expr.EList _ | Expr.ESet _ -> false
      | _ -> true
    in
    match (pred, lvl, insouts) with
    | Perm, None, [ q ] when level_shaped q ->
        (* [ex_produce_res]: the level as given; the layer's relation reads it
           as a natural number *)
        let* () = Delayed.assume_types [ (q, Type.IntType) ] in
        Delayed.return ~learned:[ Expr.Infix.(Expr.zero_i <= q) ] (Some q, blk)
    | Perm, Some _, [ q ] when level_shaped q -> Delayed.vanish ()
    | Perm, _, _ ->
        (* A level is a number, never a permission's name: Gillian-C's
           ["Freeable"] is ill-shaped here, and raises as an argument without
           its predicate's shape does in Gillian-C ([fail_ungracefully]). *)
        Fmt.failwith "PermLayer: perm takes one out, an integer level, got %a"
          Fmt.(Dump.list Expr.pp)
          insouts
    | Sub p, _, _ ->
        let+ blk' = B.produce p blk insouts in
        (lvl, blk')

  let compose (l1, b1) (l2, b2) =
    let open Delayed.Syntax in
    let* l = Combinators.Exclusive.compose l1 l2 in
    let+ b = B.compose b1 b2 in
    (l, b)

  (** What [free] lacks: the permission where no level is held, and what the
      block lacks, if anything ([Permission_Stack_Block.B.lack_outs]). *)
  type lack = { perm_missing : bool; block : B.lack option }
  [@@deriving show, yojson]

  (* [Permission_Stack_Block.B]: without the level nothing refuses and the
     block is not exclusive, so [free] lacks the permission; below 3 it is an
     error ([refuse], [srefuse]); otherwise the block decides. The
     level's test is one [--assume-level] cuts ([Cuts.level]). *)
  let free_test (lvl, blk) =
    let open Delayed.Syntax in
    match lvl with
    | None ->
        let+ a = B.free_test blk in
        let block =
          match a with
          | Sigs.Lacks l -> Some l
          | Sigs.Frees | Sigs.Refuses _ -> None
        in
        Sigs.Lacks { perm_missing = true; block }
    | Some e ->
        Cuts.branch ~flag:Cuts.level ~pass_is_then:false
          Expr.Infix.(e < Expr.int lvl_freeable)
          ~then_:(fun () -> Delayed.return (Sigs.Refuses Free_too_low))
          ~else_:(fun () ->
            let+ a = B.free_test blk in
            match a with
            | Sigs.Frees -> Sigs.Frees
            | Sigs.Refuses e -> Sigs.Refuses (Block e)
            | Sigs.Lacks l ->
                Sigs.Lacks { perm_missing = false; block = Some l })

  (* Exclusive exactly when the level reaches 3 and the block is exclusive
     ([ShapedStack.v] [free_covered_exclusive]). *)
  let is_exclusively_owned (lvl, blk) args =
    match lvl with
    | None -> Delayed.return false
    | Some e ->
        if%ent Expr.Infix.(Expr.int lvl_freeable <= e) then
          B.is_exclusively_owned blk args
        else Delayed.return false

  (* [ShapedStack.v] [perm_empty]: no level, no bound, no owned cell *)
  let is_empty (lvl, blk) = Option.is_none lvl && B.is_empty blk

  let is_concrete (lvl, blk) =
    Option.fold ~none:true ~some:Expr.is_concrete lvl && B.is_concrete blk

  (* [PermissionLayer.v] [cmm_init]: a fresh block is at level 3 *)
  let alloc ~size =
    let open Delayed.Syntax in
    let+ blk = B.alloc ~size in
    (Some (Expr.int lvl_freeable), blk)

  let alloc_zeroed ~size =
    let open Delayed.Syntax in
    let+ blk = B.alloc_zeroed ~size in
    (Some (Expr.int lvl_freeable), blk)

  (* Allocation branches on the size, which [instantiate] cannot do; blocks are
     allocated through [alloc]. *)
  let instantiate _ =
    failwith "PermLayer.instantiate: a block is allocated with [alloc]"

  let substitution sub (lvl, blk) =
    let open Delayed.Syntax in
    let lvl' = Option.map (Subst.subst_in_expr sub ~partial:true) lvl in
    let+ blk' = B.substitution sub blk in
    (lvl', blk')

  let lvars (lvl, blk) =
    SS.union (Option.fold ~none:SS.empty ~some:Expr.lvars lvl) (B.lvars blk)

  let alocs (lvl, blk) =
    SS.union (Option.fold ~none:SS.empty ~some:Expr.alocs lvl) (B.alocs blk)

  let assertions (lvl, blk) =
    let perm =
      match lvl with
      | None -> []
      | Some e -> [ (Perm, [], [ e ]) ]
    in
    perm
    @ List.map (fun (p, ins, outs) -> (Sub p, ins, outs)) (B.assertions blk)

  let assertions_others (_, blk) = B.assertions_others blk

  let get_recovery_tactic (_, blk) = function
    | Block e -> B.get_recovery_tactic blk e
    | _ -> Recovery_tactic.none

  let can_fix e = classify e = Sigs.Miss
  let fresh () = Expr.LVar (LVar.alloc ())

  let perm_fix () =
    let q = fresh () in
    [ Fix.CorePred (Perm, [], [ q ]); Fix.Types [ (q, Type.IntType) ] ]

  let lift_fix (f : B.pred Fix.t) : pred Fix.t =
    List.map
      (function
        | Fix.CorePred (p, ins, outs) -> Fix.CorePred (Sub p, ins, outs)
        | Fix.Types tys -> Fix.Types tys)
      f

  let bounds_fixes () = List.map lift_fix (B.bounds_fixes ())

  (* [BiAbductionFixes.v] [sub_miss_fixes]: the permission at a fresh level,
     and the block's own fixes *)
  let get_fixes = function
    | Perm_missing _ -> [ perm_fix () ]
    | Block e when B.classify e = Sigs.Miss -> List.map lift_fix (B.get_fixes e)
    | _ -> []

  (* [BiAbductionFixes.v] [read_free]: the permission if missing, in front of
     each of the block's alternatives *)
  let lack_fixes { perm_missing; block } =
    let alternatives =
      match block with
      | None -> [ [] ]
      | Some l -> List.map lift_fix (B.lack_fixes l)
    in
    let perm = if perm_missing then perm_fix () else [] in
    List.map (fun f -> perm @ f) alternatives

  (* [BiAbductionFixes.v] [move_miss_fixes]: the permission, or the block's
     fixes of the window *)
  let window_fixes e ~lo ~hi =
    match e with
    | Perm_missing _ -> [ perm_fix () ]
    | Block b -> List.map lift_fix (B.window_fixes b ~lo ~hi)
    | _ -> []

  (* An absent block misses its permission first ([move_miss_fixes]) *)
  let absent_window_fixes ~lo:_ ~hi:_ = [ perm_fix () ]

  type subtree = B.subtree

  let load_subtree (lvl, blk) ~lo ~hi =
    with_level lvl lvl_readable (fun () ->
        DR.map_error (B.load_subtree blk ~lo ~hi) (fun e -> Block e))

  let store_subtree (lvl, blk) ~lo w =
    with_level lvl lvl_writable (fun () ->
        DR.map
          (DR.map_error (B.store_subtree blk ~lo w) (fun e -> Block e))
          (fun blk' -> (lvl, blk')))

  let zeros_subtree = B.zeros_subtree
  let mark_subtree = B.mark_subtree
end
