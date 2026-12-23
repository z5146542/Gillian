(** The memory a run uses: one of the stacks, chosen when the init data arrives.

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

open Monadic
module Combinators = Gillian.Combinators
module Fix = Combinators.Fix
module Recovery_tactic = Gillian.General.Recovery_tactic

type stack = CompCert | CompCertNoGlobals

let stack_name = function
  | CompCert -> "CompCert"
  | CompCertNoGlobals -> "CompCertNoGlobals"

(** [--full-stack]: bi-abduction keeps the full stack for every program *)
let full_stack = ref false

(** The stack chosen for the run; the full stack until [choose] is called. *)
let current = ref CompCert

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
  else if !Config.allocated_functions && has_functions genv then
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
  current := stack;
  if Gillian.Utils.Exec_mode.is_biabduction_exec mode && not !named then (
    named := true;
    at_exit (fun () -> Fmt.pr "STACK: %s, %s@." (stack_name stack) why))

(** What a stack is to the instance: a Gillian state model, and the leak check's
    test. *)
module type MEMORY = sig
  include Combinators.MyMonadicSMemory.S

  val sure_is_nonempty : t -> bool
end

(** A state of one of two stacks: [F], the full stack, or [N], the stack without
    levels. An operation on a state of one stack with an action, a predicate or
    a state of the other raises: within a run all are of the stack chosen. *)
module Make (F : MEMORY) (N : MEMORY) : MEMORY = struct
  type t = Full of F.t | No_globals of N.t

  let mixed what =
    Fmt.failwith "Stacks.Choice: %s of both stacks in one run" what

  let to_yojson = function
    | Full s -> F.to_yojson s
    | No_globals s -> N.to_yojson s

  let of_yojson j =
    match !current with
    | CompCert -> Result.map (fun s -> Full s) (F.of_yojson j)
    | CompCertNoGlobals -> Result.map (fun s -> No_globals s) (N.of_yojson j)

  let pp fmt = function
    | Full s -> F.pp fmt s
    | No_globals s -> N.pp fmt s

  type err_t = Full_err of F.err_t | No_globals_err of N.err_t

  let pp_err_t fmt = function
    | Full_err e -> F.pp_err_t fmt e
    | No_globals_err e -> N.pp_err_t fmt e

  let show_err_t = Fmt.to_to_string pp_err_t

  let err_t_to_yojson = function
    | Full_err e -> F.err_t_to_yojson e
    | No_globals_err e -> N.err_t_to_yojson e

  let err_t_of_yojson j =
    match !current with
    | CompCert -> Result.map (fun e -> Full_err e) (F.err_t_of_yojson j)
    | CompCertNoGlobals ->
        Result.map (fun e -> No_globals_err e) (N.err_t_of_yojson j)

  type action = Full_action of F.action | No_globals_action of N.action

  let action_from_str s =
    match !current with
    | CompCert -> Option.map (fun a -> Full_action a) (F.action_from_str s)
    | CompCertNoGlobals ->
        Option.map (fun a -> No_globals_action a) (N.action_from_str s)

  let action_to_str = function
    | Full_action a -> F.action_to_str a
    | No_globals_action a -> N.action_to_str a

  type pred = Full_pred of F.pred | No_globals_pred of N.pred

  let pred_to_yojson = function
    | Full_pred p -> F.pred_to_yojson p
    | No_globals_pred p -> N.pred_to_yojson p

  let pred_of_yojson j =
    match !current with
    | CompCert -> Result.map (fun p -> Full_pred p) (F.pred_of_yojson j)
    | CompCertNoGlobals ->
        Result.map (fun p -> No_globals_pred p) (N.pred_of_yojson j)

  let pred_from_str s =
    match !current with
    | CompCert -> Option.map (fun p -> Full_pred p) (F.pred_from_str s)
    | CompCertNoGlobals ->
        Option.map (fun p -> No_globals_pred p) (N.pred_from_str s)

  let pred_to_str = function
    | Full_pred p -> F.pred_to_str p
    | No_globals_pred p -> N.pred_to_str p

  let empty () =
    match !current with
    | CompCert -> Full (F.empty ())
    | CompCertNoGlobals -> No_globals (N.empty ())

  let full_outcome r =
    Result.map (fun (s, outs) -> (Full s, outs)) r
    |> Result.map_error (fun e -> Full_err e)

  let no_globals_outcome r =
    Result.map (fun (s, outs) -> (No_globals s, outs)) r
    |> Result.map_error (fun e -> No_globals_err e)

  let[@inline] execute_action action s args =
    let open Delayed.Syntax in
    match (action, s) with
    | Full_action a, Full s ->
        let+ r = F.execute_action a s args in
        full_outcome r
    | No_globals_action a, No_globals s ->
        let+ r = N.execute_action a s args in
        no_globals_outcome r
    | _ -> mixed "an action and a state"

  let[@inline] consume pred s ins =
    let open Delayed.Syntax in
    match (pred, s) with
    | Full_pred p, Full s ->
        let+ r = F.consume p s ins in
        full_outcome r
    | No_globals_pred p, No_globals s ->
        let+ r = N.consume p s ins in
        no_globals_outcome r
    | _ -> mixed "a predicate and a state"

  let[@inline] produce pred s args =
    let open Delayed.Syntax in
    match (pred, s) with
    | Full_pred p, Full s ->
        let+ s' = F.produce p s args in
        Full s'
    | No_globals_pred p, No_globals s ->
        let+ s' = N.produce p s args in
        No_globals s'
    | _ -> mixed "a predicate and a state"

  let compose s1 s2 =
    let open Delayed.Syntax in
    match (s1, s2) with
    | Full a, Full b ->
        let+ s = F.compose a b in
        Full s
    | No_globals a, No_globals b ->
        let+ s = N.compose a b in
        No_globals s
    | _ -> mixed "two states"

  let is_exclusively_owned s e =
    match s with
    | Full s -> F.is_exclusively_owned s e
    | No_globals s -> N.is_exclusively_owned s e

  let is_empty = function
    | Full s -> F.is_empty s
    | No_globals s -> N.is_empty s

  let is_concrete = function
    | Full s -> F.is_concrete s
    | No_globals s -> N.is_concrete s

  let instantiate args =
    match !current with
    | CompCert ->
        let s, outs = F.instantiate args in
        (Full s, outs)
    | CompCertNoGlobals ->
        let s, outs = N.instantiate args in
        (No_globals s, outs)

  let assertions = function
    | Full s ->
        List.map
          (fun (p, ins, outs) -> (Full_pred p, ins, outs))
          (F.assertions s)
    | No_globals s ->
        List.map
          (fun (p, ins, outs) -> (No_globals_pred p, ins, outs))
          (N.assertions s)

  let assertions_others = function
    | Full s -> F.assertions_others s
    | No_globals s -> N.assertions_others s

  let can_fix = function
    | Full_err e -> F.can_fix e
    | No_globals_err e -> N.can_fix e

  let get_fixes = function
    | Full_err e ->
        Fix.map_corepred
          (fun (p, ins, outs) -> (Full_pred p, ins, outs))
          (F.get_fixes e)
    | No_globals_err e ->
        Fix.map_corepred
          (fun (p, ins, outs) -> (No_globals_pred p, ins, outs))
          (N.get_fixes e)

  let get_recovery_tactic s e =
    match (s, e) with
    | Full s, Full_err e -> F.get_recovery_tactic s e
    | No_globals s, No_globals_err e -> N.get_recovery_tactic s e
    | _ -> Recovery_tactic.none

  let lvars = function
    | Full s -> F.lvars s
    | No_globals s -> N.lvars s

  let alocs = function
    | Full s -> F.alocs s
    | No_globals s -> N.alocs s

  let substitution sub s =
    let open Delayed.Syntax in
    match s with
    | Full s ->
        let+ s' = F.substitution sub s in
        Full s'
    | No_globals s ->
        let+ s' = N.substitution sub s in
        No_globals s'

  let list_actions () =
    match !current with
    | CompCert ->
        List.map
          (fun (a, ins, outs) -> (Full_action a, ins, outs))
          (F.list_actions ())
    | CompCertNoGlobals ->
        List.map
          (fun (a, ins, outs) -> (No_globals_action a, ins, outs))
          (N.list_actions ())

  let list_preds () =
    match !current with
    | CompCert ->
        List.map
          (fun (p, ins, outs) -> (Full_pred p, ins, outs))
          (F.list_preds ())
    | CompCertNoGlobals ->
        List.map
          (fun (p, ins, outs) -> (No_globals_pred p, ins, outs))
          (N.list_preds ())

  let sure_is_nonempty = function
    | Full s -> F.sure_is_nonempty s
    | No_globals s -> N.sure_is_nonempty s
end
