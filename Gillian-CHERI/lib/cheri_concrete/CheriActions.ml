(** Two tests on values ([CheriActions.v]). *)

open Cse_concrete.Val

let is_null = function
  | VInt i -> Z.equal i Z.zero
  | _ -> false

let is_undef = function
  | VNull | VUndef -> true
  | _ -> false
