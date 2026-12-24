(** The capability stack's step ([CheriStack.v], [Cheri_Layers]): the checks
    ([CheriAuthorise], [CheriFree]) as programs over the tags ([CheriTags]),
    which are programs over the memory of the capability's block. *)

open Cse_concrete.ProgramAdder

(** The memory below the layers, under the names of its actions *)
module Below = struct
  module SM = CheriMemory.ShapedMemory

  type t = SM.t

  (** The action declines a move that may change a tag: the memory's keeps every
      one, wherever it takes it. *)
  exception Uncovered_move

  let initial = SM.initial
  let pp = SM.pp

  (** The move that keeps tags is the memory's where it takes whole places to
      whole places ([CheriMoveEntry.v] [store_placed], [clear]): there no tag
      changes. *)
  let covered : Cse_concrete.Val.t list -> bool = function
    | [ VPtr (_, dst); VPtr (_, src); VInt n ] ->
        let whole z = ListPayload.(aligned z chunk) in
        whole dst && whole src && whole n
    | _ -> true

  let step mu (a : Actions.block_action) vs =
    let act a = SM.step mu a vs in
    match a with
    | Load -> act SM.load
    | Store -> act SM.store
    | Alloc -> act SM.alloc
    | Free -> act SM.free
    | Valid -> act SM.valid_pointer
    | Move Keep when covered vs -> act SM.move
    | Move _ -> raise Uncovered_move
end

module Stack = struct
  type t = Below.t

  let initial = Below.initial
  let pp = Below.pp

  (** The tags' step *)
  let tagged mu a vs = run Below.step mu mu (CheriTags.program a vs)

  (** [Cheri_Free.cprogram] *)
  let program (a : Actions.freeing_action) vs =
    match (a, vs) with
    | Checked a, _ -> CheriAuthorise.program a vs
    | Checked_free, [ v ] -> CheriFree.free v
    | Checked_free, _ -> fail "Type"

  let step mu a vs = run tagged mu mu (program a vs)
end
