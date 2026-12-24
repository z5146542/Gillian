(** What a step of the concrete memory gives an instance: its outputs, or an
    error of the program that carries the memory's outcome (an error, or a miss,
    which in a whole memory is an error too) and its outputs, as the memory
    gives them. *)

module Literal = Gillian.Gil_syntax.Literal

type err_t = {
  action : string;  (** the action, as the runtime names it *)
  outcome : string;  (** ["error"] or ["miss"] *)
  outs : Literal.t list;  (** the memory's outputs *)
}
[@@deriving yojson]

let pp_err_t fmt { action; outcome; outs } =
  Fmt.pf fmt "@[<h>%s: %s %a@]" action outcome
    (Fmt.brackets (Fmt.list ~sep:(Fmt.any ";@ ") Literal.pp))
    outs

let show_err_t = Fmt.to_to_string pp_err_t

let outcome_name : Val.coutcome -> string = function
  | Cout_ok -> "ok"
  | Cout_err -> "error"
  | Cout_miss -> "miss"

(** A value the memory gives, as a literal; [cap] is the instance's form of a
    capability. *)
let rec lit_of_val ~(cap : Val.capability -> Literal.t) : Val.t -> Literal.t =
  function
  | VNull -> Null
  | VUndef -> Undefined
  | VBool b -> Bool b
  | VNat n | VInt n -> Int n
  | VLoc l -> Loc l
  | VPtr (l, o) -> LList [ Loc l; Int o ]
  | VCap c -> cap c
  | VString s -> String s
  | VList vs -> LList (List.map (lit_of_val ~cap) vs)
  | VSingle f -> LList [ String "single"; Num f ]
  | VFloat f -> LList [ String "float"; Num f ]

(** The answer of the action [name] whose step gave [co], [mem] and [outs]. *)
let of_step ~cap name ((co : Val.coutcome), mem, outs) =
  match co with
  | Cout_ok -> Ok (mem, outs)
  | Cout_err | Cout_miss ->
      Error
        {
          action = name;
          outcome = outcome_name co;
          outs = List.map (lit_of_val ~cap) outs;
        }
