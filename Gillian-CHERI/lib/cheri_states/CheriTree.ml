(** The block tree over the capability's node ([CheriNode.v], [Cheri_Node]),
    with its trees shown: a move's window is one. *)

include Cse_states.BlockTree.Make_unsealed (CheriNode)
