(** The memories below the capability layers: CompCert's assembly over the
    capability's block, without the permission level, and over the level on that
    block. *)

module Block = CheriPlaced.Make (CheriTree)

(** Below [Cheri_Stack_F] of [CheriStack.v] *)
module No_level = Stacks.CC_Stack.Make (ListPayload) (Block)

(** Below [Cheri_Level_Stack_F] *)
module Level =
  Stacks.CC_Stack.Make (ListPayload) (Cse_states.PermLayer.Make (Block))
