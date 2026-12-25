(** The memory below the checks ([CheriActions.v]), and what a program over its
    actions ([Actions.block_action]) may answer. *)

open Gil_syntax
open Monadic
module DR = Delayed_result

(** Every branch of this memory. A test may be a field of a capability, its tag
    or a permission, and that may be a variable. *)
module Fast = struct
  (** [test], with an equation for each value in it that stands as a test by
      itself. The engine asks its solver a question with the types of the
      question's own variables. A fact of the path that is a lone variable
      reaches the solver without a type, and is an error there. *)
  let rec equations (test : Expr.t) : Expr.t =
    match test with
    | LVar _ | BinOp (_, LstNth, _) -> Expr.Infix.(test == Expr.true_)
    | UnOp (Not, e) -> UnOp (Not, equations e)
    | BinOp (a, ((And | Or | Impl) as op), b) ->
        BinOp (equations a, op, equations b)
    | _ -> test

  let branch_on test ~then_ ~else_ =
    Cse_states.Fast.Delayed.branch_on (equations test) ~then_ ~else_
end

(** The memory below. *)
module type BELOW = sig
  type t
  type err_t [@@deriving show, yojson]

  val run :
    Actions.block_action ->
    t ->
    Expr.t list ->
    (t * Expr.t list, err_t) result Delayed.t
end

(** A program's failure *)
type 'e failure =
  | Refused of string  (** a check's, by its name: an error of the program *)
  | Abort of string  (** the case is not covered, and the path is given up *)
  | Below of 'e
[@@deriving show, yojson]

let refuse err = DR.error (Refused err)

(** An answer of the memory below, in a program over it *)
let lift_below r = DR.map_error r (fun e -> Below e)

(** [schecks]: each test has the error of the program that stops there. *)
let rec checks tests k =
  match tests with
  | [] -> k ()
  | (test, err) :: tests ->
      Fast.branch_on test
        ~then_:(fun () -> checks tests k)
        ~else_:(fun () -> refuse err)

(** NULL, among the addresses and the values: the integer 0 *)
let null = Expr.EList [ Expr.string "long"; Expr.zero_i ]

(** An integer among the values, and the number it holds *)
let is_int e =
  let open Expr.Infix in
  let head = Expr.list_nth e 0 in
  CapValue.all
    (CapValue.is_list_of 2 e
    @ [
        (fun () -> head == Expr.string "int" || head == Expr.string "long");
        (fun () -> CapValue.has_type (Expr.list_nth e 1) IntType);
      ])

let number e = Expr.list_nth e 1

(** [sis_null] *)
let is_null e =
  CapValue.all
    [ (fun () -> is_int e); (fun () -> Expr.Infix.(number e == Expr.zero_i)) ]

(** [sis_undef]: undefined is two values, [undefined] and [null] *)
let is_undef e =
  Expr.Infix.(CapValue.has_type e NullType || CapValue.has_type e UndefinedType)

(** The first of [kinds] whose test holds of a value, or [none]. A kind has a
    question of its own, and what follows it a type environment of its own: in
    one formula with a list's test the engine takes the value for a list, and
    the first type that a path records reaches the others
    ([Cse_states.Node.own_type_env]).

    An integer, and NULL, come before a capability and a fragment. That a value
    is not one of those is a formula in which its second element is a list, and
    under it the engine finds no path where that element is a number: the
    integer's path would be lost without a word. *)
let rec by_kind kinds ~none =
  let own k () = Cse_states.PointerNode.own_type_env (k ()) in
  match kinds with
  | [] -> none ()
  | (test, k) :: kinds ->
      Fast.branch_on test ~then_:(own k)
        ~else_:(own (fun () -> by_kind kinds ~none))

(** [k] of a value for which [test] holds, a capability's or a fragment's test,
    and [other] of any other value: undefined and an integer are asked for
    before it. *)
let if_list test v k ~other =
  by_kind [ (is_undef v, other); (is_int v, other); (test v, k) ] ~none:other

let if_fragment v k ~other = if_list CapValue.is_fragment v k ~other
let if_cap v k ~other = if_list CapValue.is_cap v k ~other
