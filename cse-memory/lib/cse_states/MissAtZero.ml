(** A block whose empty state misses where the block would err ([MissAtZero.v],
    [Miss_At_Zero]).

    [Make (B)] is [B], except at a state [B.is_empty] holds of: there an action
    that [B] answers with an error misses instead ([Block_missing]), and the
    state is unchanged. A miss of [B] at the empty state keeps [B]'s own miss,
    and every other answer is [B]'s.

    The empty state is the map's absent entry, and a freed block's, so whatever
    such a block is asked, the answer is that it is missing: a load or store
    with an offset not aligned to its chunk, a chunk the block does not know, or
    arguments of the wrong shape. The fix is the block's bound, after which the
    block's own test answers. Where the offset may or may not be aligned, the
    block's alignment test branches first, and each side answers as above. Over
    a freed block a miss is a use after free ([FreeOverride]), so there every
    load and store is a use after free.

    Over the permission level it never fires: at the level's empty state every
    action misses, a load, a store or [dropperm] for want of the level, and a
    validity query, which the block answers, for want of the bound. *)

open Monadic
module DR = Delayed_result

module Make (B : Sigs.FREE_BLOCK) :
  Sigs.FREE_BLOCK
    with type t = B.t
     and type action = B.action
     and type pred = B.pred
     and type lack = B.lack
     and type subtree = B.subtree = struct
  type t = B.t [@@deriving yojson]

  let pp = B.pp

  type err_t =
    | Block_missing
        (** a miss: an action the block answers with an error, at a block
            holding nothing ([zero_miss_outs]); the bound is its fix *)
    | Sub of B.err_t
  [@@deriving show, yojson]

  let classify = function
    | Block_missing -> Sigs.Miss
    | Sub e -> B.classify e

  let lift r = Result.map_error (fun e -> Sub e) r

  type action = B.action

  let action_from_str = B.action_from_str
  let action_to_str = B.action_to_str
  let is_valid_pointer = B.is_valid_pointer
  let list_actions = B.list_actions

  type pred = B.pred [@@deriving yojson]

  let pred_from_str = B.pred_from_str
  let pred_to_str = B.pred_to_str
  let list_preds = B.list_preds
  let empty = B.empty

  (* [mz_eval]: [MZ_zero_err] at the empty state, [MZ_step] otherwise *)
  let[@inline] execute_action action blk args =
    let open Delayed.Syntax in
    let+ r = B.execute_action action blk args in
    match r with
    | Error e when B.classify e = Sigs.Error && B.is_empty blk ->
        Error Block_missing
    | r -> lift r

  let[@inline] consume pred blk ins =
    let open Delayed.Syntax in
    let+ r = B.consume pred blk ins in
    lift r

  let produce = B.produce
  let compose = B.compose
  let is_exclusively_owned = B.is_exclusively_owned
  let is_empty = B.is_empty
  let is_concrete = B.is_concrete
  let instantiate = B.instantiate
  let assertions = B.assertions
  let assertions_others = B.assertions_others
  let substitution = B.substitution
  let lvars = B.lvars
  let alocs = B.alocs
  let alloc = B.alloc
  let alloc_zeroed = B.alloc_zeroed

  type lack = B.lack [@@deriving show, yojson]

  let lift_answer a =
    Delayed.map a (function
      | Sigs.Frees -> Sigs.Frees
      | Sigs.Refuses e -> Sigs.Refuses (Sub e)
      | Sigs.Lacks l -> Sigs.Lacks l)

  let free_test blk = lift_answer (B.free_test blk)

  let free_with args =
    Option.map (fun test blk -> lift_answer (test blk)) (B.free_with args)

  let freed_answer = B.freed_answer
  let exclusive = B.exclusive
  let lack_fixes = B.lack_fixes

  let can_fix = function
    | Block_missing -> true
    | Sub e -> B.can_fix e

  let bounds_fixes = B.bounds_fixes

  (* [BiAbductionFixes.v]: the missing block's fix is the bound ([r_bounds]) *)
  let get_fixes = function
    | Block_missing -> bounds_fixes ()
    | Sub e -> B.get_fixes e

  let get_recovery_tactic blk = function
    | Block_missing -> Gillian.General.Recovery_tactic.none
    | Sub e -> B.get_recovery_tactic blk e

  type subtree = B.subtree

  let sub e = Sub e
  let load_subtree blk ~lo ~hi = DR.map_error (B.load_subtree blk ~lo ~hi) sub
  let store_subtree blk ~lo w = DR.map_error (B.store_subtree blk ~lo w) sub
  let zeros_subtree = B.zeros_subtree
  let mark_subtree = B.mark_subtree

  (* A window is never the empty state's action ([Move_Entry] is [B]'s), so a
     window's error is [B]'s *)
  let window_fixes e ~lo ~hi =
    match e with
    | Block_missing -> []
    | Sub e -> B.window_fixes e ~lo ~hi

  let absent_window_fixes = B.absent_window_fixes
end
