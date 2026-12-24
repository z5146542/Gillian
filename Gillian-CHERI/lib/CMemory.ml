(** The instance's concrete memory: the capability layers' step
    ([Cheri_concrete.CheriStack]) over the concrete memory of the capability's
    block, as Gillian's.

    The actions are those that the runtime calls ([runtime/*.gil]), by the names
    of the symbolic memory's. A program's values cross to the memory's and back
    ([CheriOperations]). An action that does not succeed is an error of the
    program, with the memory's outcome and outputs. *)

open Gillian.Concrete
module Literal = Gillian.Gil_syntax.Literal
module Answer = Cse_concrete.Answer
module Stack = Cheri_concrete.CheriStack.Stack
module Operations = Cheri_concrete.CheriOperations

type init_data = Global_env.t
type vt = Values.t
type st = Subst.t
type err_t = Answer.err_t [@@deriving yojson]
type t = Stack.t
type action_ret = (t * vt list, err_t) result

let pp_err_t = Answer.pp_err_t
let show_err_t = Answer.show_err_t
let pp_err = pp_err_t
let init (_ : init_data) = Stack.initial
let copy x = x
let pp = Stack.pp
let cap = Operations.to_program ~size:Z.one

(** The memory's step: [answer] is a program's form of what it answers. *)
let run name mem action args ~answer : action_ret =
  Stack.step mem action (Operations.args_to_memory action args)
  |> Answer.of_step ~cap name
  |> Result.map (fun (mem, outs) -> (mem, List.map answer outs))

(** A number read at a chunk that is not the capability's: a [long] at eight
    bytes, and an [int] at fewer *)
let number chunk : Cse_concrete.Val.t -> Literal.t = function
  | VInt i ->
      LList
        [ String (if String.equal chunk "int64" then "long" else "int"); Int i ]
  | v -> Operations.of_memory v

(** What sets up a global is given a location and a bare integer, and answers
    nothing. *)
let set_up name mem action args : action_ret =
  let value : Literal.t -> Cse_concrete.Val.t = function
    | Loc l -> VLoc l
    | l -> Operations.size_to_memory l
  in
  Stack.set_up mem action (List.map value args)
  |> Answer.of_step ~cap name
  |> Result.map (fun (mem, _) -> (mem, []))

let execute_action name mem (args : vt list) : action_ret =
  let run = run name mem in
  match (Actions.(named freeing) name, args) with
  | Some (Checked Checked_load as a), [ _; String chunk ]
    when not (String.equal chunk "cap") -> run a args ~answer:(number chunk)
  | Some a, _ -> run a args ~answer:Operations.of_memory
  | None, _ -> (
      match Actions.(named set_up name, named operations name) with
      | Some a, _ -> set_up name mem a args
      | None, None -> Fmt.failwith "Action not found: %s" name
      | None, Some op -> (
          match Operations.execute op args with
          | Ok outs -> Ok (mem, outs)
          | Error err ->
              Error { action = name; outcome = "error"; outs = [ String err ] })
      )
