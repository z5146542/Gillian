(** Cases bi-abduction ([act]) may leave unexplored, each behind a flag of the
    command line ([CParserAndCompiler.TargetLangOptions]) and off by default.

    Bi-abduction is under-approximate: each outcome it reports, under every
    valuation of its path condition, has a concrete run. Leaving an outcome
    unexplored keeps that, and so does adding a fact to a path. A cut does only
    these: at a test with a passing and a failing side it takes the passing side
    whenever that side is satisfiable, adding it to the path; it takes the
    failing side only where the passing side is unsatisfiable and the failing
    side satisfiable, so where failure is certain. The fact added stands in the
    inferred postcondition, as every fact a path learns does: the precondition
    is made from the anti-frame, which receives the fixes alone. Where the
    solver answers neither, the test branches as it does without the flag.

    Verification and symbolic testing are over-approximate, where leaving a
    failing outcome unexplored would hide a bug, so a flag is refused there
    ([check_mode]) and is inert outside bi-abduction ([active]). *)

open Gil_syntax
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime

(** [--assume-aligned]: an access's offset is a multiple of its chunk's size *)
let aligned = ref false

(** [--assume-level]: a block's level reaches what the action needs *)
let level = ref false

(** [--assume-no-wrap]: an offset or a size crossing the pointer boundary lies
    in [\[0, 2^64)] *)
let no_wrap = ref false

let flags =
  [
    ("--assume-aligned", aligned);
    ("--assume-level", level);
    ("--assume-no-wrap", no_wrap);
  ]

let in_biabduction () =
  Gillian.Utils.Exec_mode.is_biabduction_exec
    !Gillian.Utils.Config.current_exec_mode

(** Whether the cut behind [flag] applies: its flag is set and the run is
    bi-abduction. *)
let active flag = !flag && in_biabduction ()

let mode_name : Gillian.Utils.Exec_mode.t -> string = function
  | Concrete -> "concrete"
  | Verification -> "verification"
  | Symbolic -> "symbolic testing"
  | BiAbduction -> "bi-abduction"

(** The flags set, refused unless [mode] is bi-abduction. *)
let check_mode (mode : Gillian.Utils.Exec_mode.t) : (unit, string) result =
  match List.filter (fun (_, r) -> !r) flags with
  | [] -> Ok ()
  | _ when Gillian.Utils.Exec_mode.is_biabduction_exec mode -> Ok ()
  | set ->
      Error
        (Fmt.str
           "%s cut cases, which only bi-abduction (act) may do; refused in %s"
           (String.concat ", " (List.map fst set))
           (mode_name mode))

(** [if%sat guard then then_ () else else_ ()], one side of which passes
    ([pass_is_then]: the [then_] side), and with the cut behind [flag] active,
    the passing side alone where it is satisfiable, with its fact added to the
    path. *)
let branch
    ~flag
    ~pass_is_then
    (guard : Expr.t)
    ~(then_ : unit -> 'a Delayed.t)
    ~(else_ : unit -> 'a Delayed.t) : 'a Delayed.t =
  if not (active flag) then Delayed.branch_on guard ~then_ ~else_
  else
    let open Delayed.Syntax in
    let pass = if pass_is_then then guard else Expr.Infix.not guard in
    let on_pass, on_fail =
      if pass_is_then then (then_, else_) else (else_, then_)
    in
    let* pass_sat = Delayed.check_sat pass in
    if pass_sat then
      let* () = Delayed.return ~learned:[ pass ] () in
      on_pass ()
    else
      let* fail_sat = Delayed.check_sat (Expr.Infix.not pass) in
      if fail_sat then on_fail () else Delayed.branch_on guard ~then_ ~else_
