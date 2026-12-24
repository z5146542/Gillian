(** The stack a run uses, by the program and the mode: this instance's choice
    ([Stacks.Choice]) of the full stack ([Stacks.CompCert]) or the stack without
    permission levels ([Stacks.CompCertNoGlobals]).

    Bi-abduction ([act]) of a program whose symbol list has no variable runs on
    the stack without permission levels ([CompCertNoGlobals]). Such a program
    never lowers a level, so leaving the level's tests out leaves out no path a
    run of it takes; in bi-abduction, which is under-approximate, that is a cut
    and needs nothing trusted. A string literal is a variable of the symbol
    list, and a function's block under [--allocated-functions] is a block below
    [Freeable], so either keeps the full stack. [--full-stack] keeps it for
    every program.

    Every other mode runs on the full stack ([CompCert]): specifications state
    permissions, and a level a specification states is a literal, whose test
    does not branch.

    The choice is made once the program is compiled, when the engine hands the
    memory its init data ([choose]), before any state is made; every state of a
    run is of the stack chosen. In bi-abduction the stack is named on the
    standard output after the counts, in a line [STACK: ...]. *)

type stack = CompCert | CompCertNoGlobals

let stack_name = function
  | CompCert -> "CompCert"
  | CompCertNoGlobals -> "CompCertNoGlobals"

(** [--full-stack]: bi-abduction keeps the full stack for every program *)
let full_stack = ref false

let variables genv =
  String_map.fold
    (fun _ def acc ->
      match def with
      | Global_env.GlobVar name -> name :: acc
      | Global_env.FunDef _ -> acc)
    genv []
  |> List.sort String.compare

let has_functions genv =
  String_map.exists
    (fun _ -> function
      | Global_env.FunDef _ -> true
      | Global_env.GlobVar _ -> false)
    genv

(** The stack for a run of [mode] on a program with the symbols [genv], and why.
*)
let stack_for mode genv : stack * string =
  if not (Gillian.Utils.Exec_mode.is_biabduction_exec mode) then
    (CompCert, "outside bi-abduction")
  else if !full_stack then (CompCert, "--full-stack")
  else if !CGEnv.allocated_functions && has_functions genv then
    (CompCert, "--allocated-functions gives each function a block")
  else
    match variables genv with
    | [] ->
        ( CompCertNoGlobals,
          "no permission level, as the program has no global variable" )
    | names ->
        let shown, rest =
          match List.filteri (fun i _ -> i < 3) names with
          | shown when List.length names > 3 ->
              (shown, Fmt.str " and %d more" (List.length names - 3))
          | shown -> (shown, "")
        in
        ( CompCert,
          Fmt.str "the program has global variables: %s%s"
            (String.concat ", " shown) rest )

let named = ref false

(** Choose the stack for the current mode and the program's symbols. In
    bi-abduction, the stack is printed at exit, after the counts. *)
let choose genv =
  let mode = !Gillian.Utils.Config.current_exec_mode in
  let stack, why = stack_for mode genv in
  (Stacks.Choice.current :=
     match stack with
     | CompCert -> Level
     | CompCertNoGlobals -> No_level);
  if Gillian.Utils.Exec_mode.is_biabduction_exec mode && not !named then (
    named := true;
    at_exit (fun () -> Fmt.pr "STACK: %s, %s@." (stack_name stack) why))
