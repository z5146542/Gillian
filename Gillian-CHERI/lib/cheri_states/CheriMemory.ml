(** The memory below the capability layers ([CheriStack.v], [Cheri_Stack_F]):
    CompCert's assembly over the capability's block, with no permission level,
    which only a program with a global variable needs. *)

module Tree = Cse_states.BlockTree.Make (CheriNode)
module Block = CheriPlaced.Make (Tree)
include Stacks.CC_Stack.Make (ListPayload) (Block)
