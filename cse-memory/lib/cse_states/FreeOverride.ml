(** A block that may be freed: CSE's [free_mm]
    ([theories/Combinators/Freeable.v]) over a block, with [free] and a freed
    block's validity query decided by the free override ([FreeOverride.v],
    [Free_Override]).

    An entry is absent, live, or freed. The rules:
    - [free] on a live block asks the block's [free_test]: it frees the block,
      or is the error the block refuses with, or misses, reporting what the
      block lacks. On an absent block it asks the empty block, which lacks
      everything; on a freed block it is a double free. The block says which
      arguments [free] takes besides the block's location
      ([Sigs.FREE_BLOCK.free_with]): for CSE, none ([Cse]).
    - every other action runs on the live block, or on the empty one where the
      entry is absent. On a freed block it runs on the empty one too: an error
      there stays that error, and a miss becomes a use-after-free error, except
      the queries the block answers for ([Sigs.FREE_BLOCK.freed_answer]): for
      CSE, the validity queries, which answer [false].

    The predicate [perm] is the memory's, which the runtime's logic names
    ([<mem_perm>]); a block with no permission level does not hold it. Where the
    block has no [perm], consuming it aborts and producing it raises
    ([no_level]). *)

open Gil_syntax
open Monadic
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module Recovery_tactic = Gillian.General.Recovery_tactic
module Combinators = Gillian.Combinators
module Fix = Combinators.Fix

(** The refusal of what only a block's permission level answers, on a block with
    none: its message, which is also logged, since in bi-abduction an action's
    abort ends its path without a trace ([CseMemory.vanish_aborts]). *)
let no_level what =
  let msg =
    Fmt.str
      "%s needs a block's permission level, which the stack chosen for a \
       program with no global variable does not hold; --full-stack keeps the \
       level"
      what
  in
  Logging.normal (fun m -> m "%s" msg);
  msg

(** What the map and the move above need of an entry. *)
module type S = sig
  include Combinators.MyMonadicSMemory.S

  val classify : err_t -> Sigs.failure

  (** A live block of the given size ([Sigs.STACK_BLOCK.alloc]). *)
  val alloc : size:Expr.t -> t Delayed.t

  (** A live block holding zeros over its whole size. *)
  val alloc_zeroed : size:Expr.t -> t Delayed.t

  (** Holds nothing live: absent, freed, or a live block that is empty
      (Gillian-C's [SHeapTree.is_empty_or_freed]). *)
  val is_empty_or_freed : t -> bool

  type subtree

  (** The move's source window ([MoveEntry.v] [fload]): an absent block misses,
      a freed one is an error. *)
  val load_subtree : t -> lo:Expr.t -> hi:Expr.t -> (subtree, err_t) DR.t

  (** The move's destination window ([MoveEntry.v] [fstore]). *)
  val store_subtree : t -> lo:Expr.t -> subtree -> (t, err_t) DR.t

  (** The window that the store of zeros writes
      ([Sigs.STACK_BLOCK.zeros_subtree]). *)
  val zeros_subtree : size:Expr.t -> subtree Delayed.t

  (** A window with a value that the caller of a move gives for the block
      ([Sigs.STACK_BLOCK.mark_subtree]). *)
  val mark_subtree : Expr.t -> (subtree -> subtree) option

  (** The fixes of a move's window operation that missed. *)
  val window_fixes : err_t -> lo:Expr.t -> hi:Expr.t -> pred Fix.t list
end

(** CSE's answers over any block: [free] takes no argument, a freed block is
    valid nowhere, and [freed] is exclusive. *)
module Cse (B : Sigs.STACK_BLOCK) = struct
  include B

  let free_with = function
    | [] -> Some free_test
    | _ -> None

  let freed_answer a = if is_valid_pointer a then Some Expr.false_ else None
  let exclusive = true
end

module Make (P : Sigs.FREE_BLOCK) : S with type subtree = P.subtree = struct
  type t = Absent | Live of P.t | Freed [@@deriving yojson]

  let pp fmt = function
    | Absent -> Fmt.string fmt "ABSENT"
    | Freed -> Fmt.string fmt "FREED"
    | Live p -> P.pp fmt p

  type err_t =
    | Sub of P.err_t
        (** the live block's own outcome ([Freeable.v] [lift_outs]) *)
    | Use_after_free
        (** an error: an action that misses on the empty block, on a freed one
            ([CE_sub_r]) *)
    | Double_free  (** an error ([CE_free_r]) *)
    | Free_args of Expr.t list
        (** an error: [free] does not take these arguments ([CE_free_len]) *)
    | Free_miss of P.lack
        (** a miss: [free] on a block that is not wholly held, reporting what it
            lacks ([OE_free_miss], [OE_free_absent], [Free_Block.lack_outs]) *)
    | Freed_valid_pointer_args of Expr.t list
        (** an error: a validity query on a freed block with ill-shaped
            arguments ([ValidEntry.v] [FV_freed_err]) *)
    | Window_absent
        (** a miss: the move reaches an absent block ([fload_absent],
            [fstore_absent]) *)
    | Window_freed
        (** an error: the move reaches a freed block ([fload_freed],
            [fstore_freed]) *)
    | Freed_missing
        (** a miss: consuming [freed] where the entry is absent; a folded
            predicate may hold it, which the matcher may unfold *)
    | Freed_not_held  (** an abort: consuming [freed] on a live block *)
    | Consume_on_freed
        (** an abort: consuming a live block's resource on a freed block *)
    | No_level of string
        (** an abort: consuming [perm] where the block has none ([no_level]) *)
  [@@deriving show, yojson]

  let classify = function
    | Sub e -> P.classify e
    | Use_after_free
    | Double_free
    | Free_args _
    | Freed_valid_pointer_args _
    | Window_freed -> Sigs.Error
    | Free_miss _ | Window_absent | Freed_missing -> Sigs.Miss
    | Freed_not_held | Consume_on_freed | No_level _ -> Sigs.Abort

  type action = Free | Sub_action of P.action

  let action_from_str = function
    | "free" -> Some Free
    | s -> Option.map (fun a -> Sub_action a) (P.action_from_str s)

  let action_to_str = function
    | Free -> "free"
    | Sub_action a -> P.action_to_str a

  let list_actions () =
    (Free, [], [])
    :: List.map
         (fun (a, ins, outs) -> (Sub_action a, ins, outs))
         (P.list_actions ())

  type pred = Freed_pred | No_level_perm | Sub_pred of P.pred
  [@@deriving yojson]

  (* [perm] is claimed where the block has none, so that it is refused where
     it is used rather than unknown *)
  let pred_from_str = function
    | "freed" -> Some Freed_pred
    | s -> (
        match P.pred_from_str s with
        | Some p -> Some (Sub_pred p)
        | None when String.equal s "perm" -> Some No_level_perm
        | None -> None)

  let pred_to_str = function
    | Freed_pred -> "freed"
    | No_level_perm -> "perm"
    | Sub_pred p -> P.pred_to_str p

  let list_preds () =
    (Freed_pred, [], [])
    :: List.map
         (fun (p, ins, outs) -> (Sub_pred p, ins, outs))
         (P.list_preds ())

  let empty () = Absent

  (* [ShapedStack.v] [free_wrap]: a block holding nothing is the unit, which
     the map does not store *)
  let simplify p = if P.is_empty p then Absent else Live p

  let lift_live r =
    match r with
    | Ok (p, outs) -> Ok (simplify p, outs)
    | Error e -> Error (Sub e)

  (* [free] on a live block ([OE_free_refuse], [OE_free_ok], [OE_free_miss]):
     the block's refusal, then whether it is wholly held *)
  let free_live test p =
    let open Delayed.Syntax in
    let+ a = test p in
    match a with
    | Sigs.Frees -> Ok (Freed, [])
    | Sigs.Refuses e -> Error (Sub e)
    | Sigs.Lacks l -> Error (Free_miss l)

  let[@inline] execute_action action s args =
    let open Delayed.Syntax in
    match (action, s) with
    | Free, _ -> (
        match (P.free_with args, s) with
        | None, _ -> DR.error (Free_args args)
        | Some test, Live p -> free_live test p
        | Some test, Absent ->
            (* [OE_free_absent]: [free] on the empty block, which lacks
               everything ([Free_Block.absent_outs]) *)
            free_live test (P.empty ())
        | Some _, Freed -> DR.error Double_free)
    | Sub_action a, Live p ->
        let+ r = P.execute_action a p args in
        lift_live r
    | Sub_action a, Absent ->
        let+ r = P.execute_action a (P.empty ()) args in
        lift_live r
    | Sub_action a, Freed -> (
        match (P.freed_answer a, args) with
        (* [FV_freed]: a freed block is valid nowhere *)
        | Some answer, [ _ ] -> DR.ok (Freed, [ answer ])
        | Some _, _ -> DR.error (Freed_valid_pointer_args args)
        | None, _ -> (
            (* [CE_sub_r_err], [CE_sub_r]: the action on the empty block; its
               error is kept, its miss is a use after free. The empty block
               never succeeds, since every action needs the level, the bound or
               a byte the block holds. *)
            let+ r = P.execute_action a (P.empty ()) args in
            match r with
            | Error e when P.classify e <> Sigs.Miss -> Error (Sub e)
            | _ -> Error Use_after_free))

  let[@inline] consume pred s ins =
    let open Delayed.Syntax in
    match (pred, s) with
    | No_level_perm, _ -> DR.error (No_level (no_level "the predicate perm"))
    | Freed_pred, Freed -> DR.ok (Absent, [])
    | Freed_pred, Absent -> DR.error Freed_missing
    | Freed_pred, Live _ -> DR.error Freed_not_held
    | Sub_pred _, Freed -> DR.error Consume_on_freed
    | Sub_pred p, Live l ->
        let+ r = P.consume p l ins in
        lift_live r
    | Sub_pred p, Absent ->
        let+ r = P.consume p (P.empty ()) ins in
        lift_live r

  let[@inline] produce pred s args =
    let open Delayed.Syntax in
    match (pred, s) with
    | No_level_perm, _ -> failwith (no_level "the predicate perm")
    | Freed_pred, _ when not (List.is_empty args) ->
        Fmt.failwith
          "FreeOverride: freed takes no argument besides the location, got %a"
          Fmt.(Dump.list Expr.pp)
          args
    | Freed_pred, (Live _ | Freed) when P.exclusive -> Delayed.vanish ()
    | Freed_pred, _ -> Delayed.return Freed
    | Sub_pred p, Freed ->
        (* False on a freed block; produced on the empty block first, where a
           resource without its shape raises as it does anywhere else. *)
        let* _ = P.produce p (P.empty ()) args in
        Delayed.vanish ()
    | Sub_pred p, Live l ->
        let+ l' = P.produce p l args in
        simplify l'
    | Sub_pred p, Absent ->
        let+ l' = P.produce p (P.empty ()) args in
        simplify l'

  let compose s1 s2 =
    let open Delayed.Syntax in
    match (s1, s2) with
    | Absent, s | s, Absent -> Delayed.return s
    | Live a, Live b ->
        let+ c = P.compose a b in
        simplify c
    | _ -> Delayed.vanish ()

  let is_exclusively_owned s e =
    match s with
    | Live p -> P.is_exclusively_owned p e
    | Freed -> Delayed.return true
    | Absent -> Delayed.return false

  let is_empty = function
    | Absent -> true
    | Freed -> false
    | Live p -> P.is_empty p

  let is_concrete = function
    | Live p -> P.is_concrete p
    | Absent | Freed -> true

  let is_empty_or_freed = function
    | Absent | Freed -> true
    | Live p -> P.is_empty p

  let alloc ~size =
    let open Delayed.Syntax in
    let+ p = P.alloc ~size in
    Live p

  let alloc_zeroed ~size =
    let open Delayed.Syntax in
    let+ p = P.alloc_zeroed ~size in
    Live p

  let instantiate args =
    let p, outs = P.instantiate args in
    (Live p, outs)

  let substitution sub s =
    let open Delayed.Syntax in
    match s with
    | Live p ->
        let+ p' = P.substitution sub p in
        Live p'
    | s -> Delayed.return s

  let lvars = function
    | Live p -> P.lvars p
    | _ -> SS.empty

  let alocs = function
    | Live p -> P.alocs p
    | _ -> SS.empty

  let lift_atom (p, ins, outs) = (Sub_pred p, ins, outs)

  let assertions = function
    | Live p -> List.map lift_atom (P.assertions p)
    | Freed -> [ (Freed_pred, [], []) ]
    | Absent -> []

  let assertions_others = function
    | Live p -> P.assertions_others p
    | _ -> []

  let get_recovery_tactic s e =
    match (s, e) with
    | Live p, Sub e -> P.get_recovery_tactic p e
    | _ -> Recovery_tactic.none

  let can_fix e = classify e = Sigs.Miss

  let lift_fix (f : P.pred Fix.t) : pred Fix.t =
    List.map
      (function
        | Fix.CorePred (p, ins, outs) -> Fix.CorePred (Sub_pred p, ins, outs)
        | Fix.Types tys -> Fix.Types tys)
      f

  (* [BiAbductionFixes.v] [read_free]: what the block lacks *)
  let get_fixes = function
    | Sub e -> Fix.map_corepred lift_atom (P.get_fixes e)
    | Free_miss l -> List.map lift_fix (P.lack_fixes l)
    | _ -> []

  type subtree = P.subtree

  let load_subtree s ~lo ~hi =
    match s with
    | Live p -> DR.map_error (P.load_subtree p ~lo ~hi) (fun e -> Sub e)
    | Absent -> DR.error Window_absent
    | Freed -> DR.error Window_freed

  let store_subtree s ~lo w =
    match s with
    | Live p ->
        DR.map
          (DR.map_error (P.store_subtree p ~lo w) (fun e -> Sub e))
          (fun p' -> Live p')
    | Absent -> DR.error Window_absent
    | Freed -> DR.error Window_freed

  let zeros_subtree = P.zeros_subtree
  let mark_subtree = P.mark_subtree

  (* What an absent block misses first is the block's to say
     ([BiAbductionFixes.v] [move_miss_fixes]): its permission, or without
     a level its cells. *)
  let window_fixes e ~lo ~hi =
    match e with
    | Window_absent -> List.map lift_fix (P.absent_window_fixes ~lo ~hi)
    | Sub e -> Fix.map_corepred lift_atom (P.window_fixes e ~lo ~hi)
    | _ -> []
end
