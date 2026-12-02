(** A block's permission beside the block: CSE's permission layer
    ([PermissionLayer.v], [Permission_Layer]).

    The state is the product of an exclusive level and a block
    ([prod_mm (ex_mm Val_Embedding_Nat) T]) with the product's actions and init
    replaced. The level is CompCert's permission as a number, held once per
    block: 0 [Nonempty], 1 [Readable], 2 [Writable], 3 [Freeable]. Every check
    is a threshold, so a level above 3 behaves as 3.

    The actions:
    - a block action checks the level against its threshold (a load 1, a store
      2) and is handed to the block;
    - [dropperm] lowers a level of at least 3 to its argument;
    - [validpointer] and [weakvalidpointer] answer from the block's bound, or,
      without it, [true] where the block holds the byte at the offset (for the
      weak test, or the byte before it); they check no level.

    A block action and [dropperm] decide from the state before they read their
    arguments: without the level they miss, whatever the arguments. A validity
    query without the bound misses unless its offset names a byte the block
    holds. So the empty state misses on every action, which is what lets the
    freeable layer above turn an action on a freed block into a use-after-free
    error.

    [free] is not here: the layer above decides it from the level and the
    block's [covered] test. *)

open Gil_syntax
open Monadic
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

(** What the freeable layer above needs of this one. *)
module type S = sig
  include Combinators.MyMonadicSMemory.S

  val classify : err_t -> Sigs.failure

  (** A fresh block of the given size at the given level ([PermissionLayer.v]
      [cmm_init] at level 3). Branches on whether the size is zero. *)
  val alloc : level:int -> size:Expr.t -> t Delayed.t

  (** A block of the given size at level 3 holding one zeros node, as
      Gillian-C's [prod_zeros] initialises a global: the bound, then zeros over
      [\[0, size)] unless the size is zero. *)
  val alloc_zeroed : size:Expr.t -> t Delayed.t

  val level : t -> Expr.t option

  (** The block's [free] test ([ShapedMemory.v] [covered] without its level
      conjunct). *)
  val covered : t -> (unit, Sigs.free_report) result Delayed.t

  val is_valid_pointer : action -> bool

  type subtree

  (** The move's source window: the level must be at least 1
      ([PermissionEntry.v] [pload]). *)
  val load_subtree : t -> lo:Expr.t -> hi:Expr.t -> (subtree, err_t) DR.t

  (** The move's destination window: the level must be at least 2
      ([PermissionEntry.v] [pstore]). *)
  val store_subtree : t -> lo:Expr.t -> subtree -> (t, err_t) DR.t

  (** The permission at a fresh level. *)
  val perm_fix : unit -> pred Fix.t

  (** The bound, fresh. *)
  val bounds_fix : unit -> pred Fix.t

  (** The two ways to own [\[lo, hi)] with unknown contents: undefined bytes, or
      a byte array of fresh contents. *)
  val cells_fixes : lo:Expr.t -> hi:Expr.t -> pred Fix.t list

  (** The fixes of a move's window operation that missed. *)
  val window_fixes : err_t -> lo:Expr.t -> hi:Expr.t -> pred Fix.t list
end

module Make (B : Sigs.BLOCK) :
  S with type subtree = B.subtree and type t = Expr.t option * B.t = struct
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
    | Valid_pointer_no_bound
        (** a miss: the bound is not held, and the block holds neither the byte
            at the offset nor, for the weak test, the one before it
            ([PE_valid_miss]) *)
    | Valid_pointer_args of Expr.t list  (** an error *)
    | Perm_not_held
        (** a miss: consuming the permission where none is held
            ([ex_consume_res] aborts); a folded predicate may hold it, which the
            matcher may unfold *)
    | Perm_consume_args of Expr.t list  (** an abort *)
    | Block of B.err_t
  [@@deriving show, yojson]

  let classify = function
    | Perm_missing _ | Valid_pointer_no_bound | Perm_not_held -> Sigs.Miss
    | Perm_too_low _ | Drop_perm_args _ | Valid_pointer_args _ -> Sigs.Error
    | Drop_perm_symbolic _ | Perm_consume_args _ -> Sigs.Abort
    | Block e -> B.classify e

  type action = Tree of B.action | Drop_perm | Valid_pointer of bool

  let action_from_str = function
    | "dropperm" -> Some Drop_perm
    | "validpointer" -> Some (Valid_pointer false)
    | "weakvalidpointer" -> Some (Valid_pointer true)
    | s -> Option.map (fun a -> Tree a) (B.action_from_str s)

  let action_to_str = function
    | Drop_perm -> "dropperm"
    | Valid_pointer false -> "validpointer"
    | Valid_pointer true -> "weakvalidpointer"
    | Tree a -> B.action_to_str a

  let is_valid_pointer = function
    | Valid_pointer _ -> true
    | _ -> false

  let list_actions () =
    [
      (Drop_perm, [ "level" ], []);
      (Valid_pointer false, [ "ofs" ], [ "valid" ]);
      (Valid_pointer true, [ "ofs" ], [ "valid" ]);
    ]
    @ List.map (fun (a, ins, outs) -> (Tree a, ins, outs)) (B.list_actions ())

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
  let level (lvl, _) = lvl

  (* [PermissionLayer.v] [threshold]: a load needs [Readable], a store
     [Writable]. The block's actions are its load and its store. *)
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

  (* [svalid_at] ([PermissionLayer.v]): weakly valid at [o] when the block is
     not empty and [o <= size]; strictly valid when [o < size]. The answer is
     the comparison, with no branch. *)
  let valid_at ~bound ~ofs ~weak =
    let open Expr.Infix in
    if weak then Expr.zero_i < bound && ofs <= bound else ofs < bound

  let[@inline] execute_action action ((lvl, blk) as s) args =
    let open Delayed.Syntax in
    match action with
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
    | Valid_pointer weak -> (
        match B.bound blk with
        | None -> (
            (* Without the bound, a byte the block holds lies below the bound
               held elsewhere, so the query is true there, as CompCert's
               [valid_pointer] at that byte; the weak test also takes the byte
               before the offset, as [weak_valid_pointer] does *)
            match args with
            | [ ofs ] ->
                let true_ = DR.ok (s, [ Expr.true_ ]) in
                let* here = B.owns_byte blk ofs in
                if here then true_
                else if not weak then DR.error Valid_pointer_no_bound
                else
                  let* before = B.owns_byte blk Expr.Infix.(ofs - Expr.one_i) in
                  if before then true_ else DR.error Valid_pointer_no_bound
            | _ -> DR.error Valid_pointer_no_bound)
        | Some bound -> (
            match args with
            | [ ofs ] -> DR.ok (s, [ valid_at ~bound ~ofs ~weak ])
            | _ -> DR.error (Valid_pointer_args args)))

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

  let covered (_, blk) = B.covered blk

  (* Exclusive exactly when the level reaches 3 and the block is covered
     ([ShapedMemory.v] [free_covered_exclusive]). *)
  let is_exclusively_owned (lvl, blk) _ =
    let open Delayed.Syntax in
    match lvl with
    | None -> Delayed.return false
    | Some e ->
        if%ent Expr.Infix.(Expr.int lvl_freeable <= e) then
          let+ c = B.covered blk in
          Result.is_ok c
        else Delayed.return false

  (* [ShapedMemory.v] [perm_empty]: no level, no bound, no owned cell *)
  let is_empty (lvl, blk) = Option.is_none lvl && B.is_empty blk

  let is_concrete (lvl, blk) =
    Option.fold ~none:true ~some:Expr.is_concrete lvl && B.is_concrete blk

  let alloc ~level ~size =
    let open Delayed.Syntax in
    let+ blk = B.alloc ~size in
    (Some (Expr.int level), blk)

  let get_pred name =
    match B.pred_from_str name with
    | Some p -> p
    | None -> Fmt.failwith "PermLayer: the block has no predicate %s" name

  let alloc_zeroed ~size =
    let open Delayed.Syntax in
    let* blk = B.produce (get_pred "bounds") (B.empty ()) [ size ] in
    if%sat Expr.Infix.(size == Expr.zero_i) then
      Delayed.return (Some (Expr.int lvl_freeable), blk)
    else
      let+ blk = B.produce (get_pred "zeros") blk [ Expr.zero_i; size ] in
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

  let bounds_fix () =
    let n = fresh () in
    [
      Fix.CorePred (Sub (get_pred "bounds"), [], [ n ]);
      Fix.Types [ (n, Type.IntType) ];
    ]

  (* A byte array of unknown contents is at [int8unsigned]
     ([BiAbductionInstance.v] [byte_chunk], [span_fixes]). *)
  let cells_fixes ~lo ~hi =
    let xs = fresh () in
    [
      [ Fix.CorePred (Sub (get_pred "hole"), [ lo; hi ], []) ];
      [
        Fix.CorePred
          ( Sub (get_pred "array"),
            [ lo; Expr.Infix.(hi - lo); Expr.string "int8unsigned" ],
            [ xs ] );
        Fix.Types [ (xs, Type.ListType) ];
      ];
    ]

  (* [BiAbductionInstance.v] [sub_miss_fixes]: the permission at a fresh
     level, the bound for a validity query, and the block's own fixes for its
     cells. *)
  let get_fixes = function
    | Perm_missing _ -> [ perm_fix () ]
    | Valid_pointer_no_bound -> [ bounds_fix () ]
    | Block e when B.classify e = Sigs.Miss ->
        Fix.map_corepred
          (fun (p, ins, outs) -> (Sub p, ins, outs))
          (B.get_fixes e)
    | _ -> []

  (* [BiAbductionInstance.v] [move_miss_fixes]: the permission, or the window's
     cells *)
  let window_fixes e ~lo ~hi =
    match e with
    | Perm_missing _ -> [ perm_fix () ]
    | Block b when B.classify b = Sigs.Miss -> cells_fixes ~lo ~hi
    | _ -> []

  type subtree = B.subtree

  let load_subtree (lvl, blk) ~lo ~hi =
    with_level lvl lvl_readable (fun () ->
        DR.map_error (B.load_subtree blk ~lo ~hi) (fun e -> Block e))

  let store_subtree (lvl, blk) ~lo w =
    with_level lvl lvl_writable (fun () ->
        DR.map
          (DR.map_error (B.store_subtree blk ~lo w) (fun e -> Block e))
          (fun blk' -> (lvl, blk')))
end
