(** An action as a program over a memory's own actions ([ProgramAdder.v]): a few
    of them in order, each from the state the last one left, with a decision
    between them by the arguments and by what they answered.

    Symbolically such a program is ordinary code over [Delayed]; here it is
    data, as in the Rocq, and [run] is [cprog_run]. *)

(** [cprog] *)
type 'a prog =
  | Ret of bool * Val.t list
      (** stop with these outputs, in success or in error *)
  | Do of 'a * Val.t list * (Val.t list -> 'a prog)
      (** an action with its arguments, and what follows its outputs *)

(** One action, whose answer is the program's *)
let pass a vs = Do (a, vs, fun outs -> Ret (true, outs))

(** [cfail] *)
let fail err = Ret (false, [ Val.VString err ])

(** [cchecks]: each test has the error of the program that stops there *)
let rec checks tests p =
  match tests with
  | [] -> p ()
  | (true, _) :: tests -> checks tests p
  | (false, err) :: _ -> fail err

(** [cprog_run]: an error ends the program in the state the action left, and a
    miss in the state [mu0] the program began in *)
let rec run step mu0 mu : 'a prog -> Val.coutcome * 's * Val.t list = function
  | Ret (ok, outs) -> ((if ok then Val.Cout_ok else Cout_err), mu, outs)
  | Do (a, vs, k) -> (
      match step mu a vs with
      | Val.Cout_ok, mu1, outs -> run step mu0 mu1 (k outs)
      | Cout_err, mu1, outs -> (Cout_err, mu1, outs)
      | Cout_miss, _, outs -> (Cout_miss, mu0, outs))
