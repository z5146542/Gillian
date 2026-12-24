(** The instance's symbolic memory: the capability stack with the blocks'
    permission level, or the one without it ([CheriStack]), as a Gillian state
    model. *)

module Memory =
  Stacks.Choice.Make
    (Cheri_states.CheriStack.Level)
    (Cheri_states.CheriStack.No_level)

module Init_data = struct
  type t = Global_env.t [@@deriving yojson]

  let names_global =
    String_map.exists (fun _ -> function
      | Global_env.GlobVar _ -> true
      | Global_env.FunDef _ -> false)

  (** The level is kept, in every mode, for a program whose init data names a
      global object, a string literal among them. In any other no level is ever
      lowered. *)
  let init genv =
    CGEnv.set_init_data genv;
    Stacks.Choice.current := if names_global genv then Level else No_level
end

include Gillian.Combinators.MyMonadicSMemory.Make (Memory) (Init_data)

(** The engine asks for the constraint that made a memory error, only to print a
    model of it when an [assert] or an invariant fails. The memory names none.
*)
let get_failing_constraint _ = Gil_syntax.Expr.true_

(** Whether the memory surely holds something the program allocated: the leak
    check's test *)
let sure_is_nonempty : t -> bool = Memory.sure_is_nonempty
