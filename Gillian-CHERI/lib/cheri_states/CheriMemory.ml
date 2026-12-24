(** The memory below the capability layers ([CheriStack.v], [Cheri_Stack_F]):
    CompCert's assembly over the capability's block, with no permission level,
    which only a program with a global variable needs. *)

module Block = CheriPlaced.Make (CheriTree)
include Stacks.CC_Stack.Make (ListPayload) (Block)
