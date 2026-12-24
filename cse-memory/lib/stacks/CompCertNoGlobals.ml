(** The stack for a program with no global variable: the full stack ([CompCert])
    with the permission level left out, the stack ([CC_Stack]) over CSE's node
    layer and block ([PointerNode], [BlockTree]).

    Such a program never lowers a level, so every block it allocates stays at
    [Freeable], where the full stack's tests of the level all pass. This stack
    makes none of them: no action misses a level, and no fix provides one. What
    only a level answers, [dropperm] and the predicate [perm], is refused
    ([FreeOverride.no_level]). Bi-abduction runs on it for such a program
    (Gillian-C3's [StackChoice]). *)

module Tree = Cse_states.BlockTree.Make (Cse_states.PointerNode)
include CC_Stack.Make (Cse_states.FragmentSingle.Pointer) (Tree)
