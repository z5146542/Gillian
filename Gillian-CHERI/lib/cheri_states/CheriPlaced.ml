(** A block of the capability's node in which every set tag is in its place
    ([CheriPlaced.v]): a byte that holds a list holds a fragment of an index
    below the width [w], and a fragment whose tag is on is at an address that is
    its index modulo [w]. A tagged capability is then at a multiple of [w], and
    an untagged one may be anywhere, whole or in parts.

    The layer is a block over the block. It adds to it:
    - a store at the byte chunk of a list that is no fragment in its place is an
      error, before the block's own ([saction_asks]). A move is not asked;
    - the window of a move is stored as the move's kind says ([CheriMove]), so
      that a tag keeps its place. The kind comes with the window: a move that
      has none is the one that keeps tags;
    - a load at the byte chunk learns that the fragment it found is in its place
      ([saction_found]);
    - a resource [single] learns the same of its value, as a state of the Rocq
      that holds a tag elsewhere stands for no memory. An array's elements are
      told when they are read: at the byte chunk by the load above, and at the
      capability's by the alignment.

    It is the Rocq's layer in the modes without publication: there the condition
    of the leaves that a store replaces is empty ([overwritten_ox]). *)

open Gil_syntax
open Monadic
open CheriActions

(** What a program over the layer sees of the place of the byte [f] at [ofs]
    ([sfragment_pc]) *)
let in_place ofs f =
  let open Expr.Infix in
  let w = CheriConfig.cap_width and i = CapValue.index f in
  let here =
    Cse_states.ByteArith.fmod_nonneg ofs (Z.of_int w) == i
    || not (CapValue.tag (CapValue.fragment_cap f))
  in
  Expr.zero_i <= i && i < Expr.int w && here

(** The same of a capability at [ofs] ([scap_pc]) *)
let cap_in_place ofs c =
  let open Expr.Infix in
  Cse_states.ByteArith.aligned ofs CheriConfig.cap_chunk || not (CapValue.tag c)

module Make
    (B : Cse_states.Sigs.STACK_BLOCK with type subtree = CheriTree.tree) :
  Cse_states.Sigs.STACK_BLOCK with type t = B.t = struct
  include (
    B :
      Cse_states.Sigs.STACK_BLOCK
        with type t = B.t
         and type err_t := B.err_t
         and type action = B.action
         and type pred = B.pred
         and type lack = B.lack
         and type subtree := B.subtree)

  type err_t =
    | Misplaced
        (** an error: a list that is no fragment in its place, at one byte *)
    | Stopped of CheriMove.stop  (** a move that stores nothing *)
    | Sub of B.err_t
  [@@deriving show, yojson]

  let classify = function
    | Misplaced | Stopped (Refused _) -> Cse_states.Sigs.Error
    | Stopped (Not_covered _) -> Abort
    | Sub e -> B.classify e

  let sub e = Sub e
  let lift r = DR.map_error r sub
  let is_byte str = String.equal str (Chunk.to_string Mint8unsigned)

  let is_cap_chunk str =
    String.equal str (Chunk.to_string CheriConfig.cap_chunk)

  (** [sbyte_asks]. The kinds before the last are no lists in the Rocq. *)
  let ask_byte ofs v ~go =
    let refuse () = DR.error Misplaced in
    by_kind
      [
        (is_undef v, go);
        (is_int v, go);
        ( CapValue.is_fragment v,
          fun () -> Fast.branch_on (in_place ofs v) ~then_:go ~else_:refuse );
        (CapValue.is_cap v, go);
        (CapValue.has_type v ListType, refuse);
      ]
      ~none:go

  let execute_action action blk args =
    let below () = lift (B.execute_action action blk args) in
    let learning fact r = Delayed.return ~learned:[ fact ] r in
    match (B.action_to_str action, args) with
    | "store", [ Expr.Lit (String str); ofs; v ] when is_byte str ->
        ask_byte ofs v ~go:below
    | "load", [ Expr.Lit (String str); ofs ] when is_byte str -> (
        let open DR.Syntax in
        let** blk, outs = below () in
        match outs with
        | [ v ] ->
            let r = Ok (blk, outs) in
            if_fragment v
              (fun () -> learning (in_place ofs v) r)
              ~other:(fun () -> Delayed.return r)
        | _ -> DR.ok (blk, outs))
    | _ -> below ()

  let consume pred blk ins = lift (B.consume pred blk ins)

  let produce pred blk args =
    let go () = B.produce pred blk args in
    let learning fact () =
      match fact with
      | Expr.Lit (Bool false) -> Delayed.vanish ()
      | _ -> Delayed.bind (Delayed.return ~learned:[ fact ] ()) go
    in
    match (B.pred_to_str pred, args) with
    | "single", [ ofs; Expr.Lit (String str); v ] when is_cap_chunk str ->
        if_cap v (learning (cap_in_place ofs v)) ~other:go
    | "single", [ ofs; Expr.Lit (String str); v ] when is_byte str ->
        if_fragment v (learning (in_place ofs v)) ~other:go
    | _ -> go ()

  let free_test blk =
    let open Delayed.Syntax in
    let+ a = B.free_test blk in
    match a with
    | Cse_states.Sigs.Refuses e -> Cse_states.Sigs.Refuses (Sub e)
    | Frees -> Frees
    | Lacks l -> Lacks l

  let can_fix = function
    | Misplaced | Stopped _ -> false
    | Sub e -> B.can_fix e

  let get_fixes = function
    | Misplaced | Stopped _ -> []
    | Sub e -> B.get_fixes e

  let get_recovery_tactic blk = function
    | Misplaced | Stopped _ -> Gillian.General.Recovery_tactic.none
    | Sub e -> B.get_recovery_tactic blk e

  (** A window and what its move does with the tags in it *)
  type subtree = { window : B.subtree; tags : Actions.move_tags }

  let load_subtree blk ~lo ~hi =
    DR.map
      (lift (B.load_subtree blk ~lo ~hi))
      (fun window -> { window; tags = Keep })

  let mark_subtree = function
    | Expr.Lit (String name) ->
        Option.map (fun tags w -> { w with tags }) (Actions.(named moves) name)
    | _ -> None

  let store_subtree blk ~lo { window; tags } =
    let open DR.Syntax in
    let stopped why = Stopped why in
    let** w = DR.map_error (CheriMove.stored tags ~lo window) stopped in
    lift (B.store_subtree blk ~lo w)

  let window_fixes e ~lo ~hi =
    match e with
    | Misplaced | Stopped _ -> []
    | Sub e -> B.window_fixes e ~lo ~hi
end
