(** The capability stack's step ([CheriStack.v], [Cheri_Layers]): the checks
    ([CheriAuthorise], [CheriFree]) as programs over the memory below. *)

(** The memory below the checks, under the names of its actions *)
module type BELOW = sig
  type t

  val initial : t
  val pp : t Fmt.t

  val step :
    t ->
    Actions.block_action ->
    Cse_concrete.Val.t list ->
    Cse_concrete.Val.coutcome * t * Cse_concrete.Val.t list
end

module Make (M : BELOW) = struct
  type t = M.t

  let initial = M.initial
  let pp = M.pp

  (** [Cheri_Free.cprogram] *)
  let program (a : Actions.freeing_action) vs =
    match (a, vs) with
    | Checked a, _ -> CheriAuthorise.program a vs
    | Checked_free, [ v ] -> CheriFree.free v
    | Checked_free, _ -> Cse_concrete.ProgramAdder.fail "Type"

  let step mu a vs = Cse_concrete.ProgramAdder.run M.step mu mu (program a vs)
end

(** The library's memory at pointers. No capability is in it, so its one move is
    each of the four. *)
module Pointer_memory = struct
  module SM = Cse_concrete.PointerMemory.ShapedMemory

  type t = SM.t

  let initial = SM.initial
  let pp = SM.pp

  let action : Actions.block_action -> SM.action = function
    | Load -> SM.load
    | Store -> SM.store
    | Alloc -> SM.alloc
    | Free -> SM.free
    | Valid -> SM.valid_pointer
    | Move _ -> SM.move

  let step mu a vs = SM.step mu (action a) vs
end

module Over_pointers = Make (Pointer_memory)
