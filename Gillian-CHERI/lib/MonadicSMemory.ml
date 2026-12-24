(** The instance's symbolic memory: the capability layers ([CheriStack]) over
    the memory of the capability's block ([CheriMemory]), as a Gillian state
    model. *)

module Memory = Cheri_states.CheriMemory.Memory

module Init_data = struct
  type t = Global_env.t [@@deriving yojson]

  let init = CGEnv.set_init_data
end

include
  Gillian.Combinators.MyMonadicSMemory.Make
    (Cheri_states.CheriStack.Make (Memory)) (Init_data)

(** The engine asks for the constraint that made a memory error, only to print a
    model of it when an [assert] or an invariant fails. The memory names none.
*)
let get_failing_constraint _ = Gil_syntax.Expr.true_

(** Whether the memory surely holds something the program allocated: the leak
    check's test *)
let sure_is_nonempty : t -> bool = Memory.sure_is_nonempty
