(** The stack over a block ([CC_Stack.v], [CC_Stack]) whose nodes store the
    payload [P].

    From the bottom: the block ([Sigs.STACK_BLOCK]), its empty state's miss
    ([MissAtZero]), the freeable entry ([FreeOverride]), and the map with the
    move, allocation, the validity queries on a freed block and the pointer
    boundary ([CseMemory]). The full stack is this over the permission level
    over the tree ([CompCert]); the stack without the level is this over the
    tree ([CompCertNoGlobals]).

    Above the map is the set of defined lists ([Defined]), which is the port's
    own and not a layer of [CC_Stack]. CSE keeps the fact "every element of the
    list is defined" in the path condition ([Op1AllIn]); as a quantified formula
    there, Gillian's solver does not carry it over a list of symbolic length, so
    the port keeps it beside the memory. *)

module Genv = struct
  let genv () = !CGEnv.init_data
end

module Make
    (P : Cse_states.FragmentSingle.PAYLOAD)
    (S : Cse_states.Sigs.STACK_BLOCK) =
struct
  module Zero = Cse_states.MissAtZero.Make (Cse_states.FreeOverride.Cse (S))
  module Entry = Cse_states.FreeOverride.Make (Zero)
  module Memory = Defined.Make (P) (Cse_states.CseMemory.Make (Genv) (Entry))
end
