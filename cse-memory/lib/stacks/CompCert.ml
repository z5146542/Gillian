(** The full stack: CSE's block-tree stack at CompCert's configuration, the
    stack ([CC_Stack]) over the block's permission ([PermLayer]) over CSE's node
    layer and block ([PointerNode], [BlockTree]). Every mode runs on it but
    bi-abduction of a program with no global variable (Gillian-C3's
    [StackChoice]). *)

module Tree = Cse_states.BlockTree.Make (Cse_states.PointerNode)
module Level = Cse_states.PermLayer.Make (Tree)
include CC_Stack.Make (Cse_states.FragmentSingle.Pointer) (Level)
