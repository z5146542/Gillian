(** The capability stack's step ([CheriStack.v], [Cheri_Layers]): the checks
    ([CheriAuthorise], [CheriFree]) as programs over the tags ([CheriTags]),
    which are programs over the memory of the capability's block. *)

open Cse_concrete.ProgramAdder

(** The memory below the layers, under the names of its actions *)
module Below = struct
  module SM = CheriMemory.ShapedMemory

  type t = SM.t

  let initial = SM.initial
  let pp = SM.pp

  let step mu (a : Actions.block_action) vs =
    let act a = SM.step mu a vs in
    match a with
    | Load -> act SM.load
    | Store -> act SM.store
    | Alloc -> act SM.alloc
    | Free -> act SM.free
    | Valid -> act SM.valid_pointer
    | Move tags -> (
        match CheriMove.move_step tags mu vs with
        | Some answer -> answer
        | None -> SM.undefined "CheriStack.move")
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
