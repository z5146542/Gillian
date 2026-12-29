(** Offsets against the pointer range [\[0, 2^64)], read from the path. *)

open Gil_syntax

let modulus = Z.shift_left Z.one 64

(* [e] as a term plus a literal. *)
let split_literal = function
  | Expr.BinOp (Lit (Int c), IPlus, v) | Expr.BinOp (v, IPlus, Lit (Int c)) ->
      (v, c)
  | v -> (v, Z.zero)

(** Whether two facts of the path bound [e] in [\[0, 2^64)] by themselves: for
    [e] a term [v] plus a literal, a literal lower bound of [v] and a literal
    upper one. [false] says only that no such pair is held. An offset's bounds
    are facts of the path wherever its block's resource is, so this answers most
    checks of an access without the solver. *)
let held_in_range (pfs : Engine.PFS.t) (e : Expr.t) : bool =
  let v, c = split_literal e in
  let is_v = Expr.equal v in
  let low l = Z.geq (Z.add l c) Z.zero in
  (* [high u]: [v < u] keeps [e] below the modulus *)
  let high u = Z.leq (Z.add u c) modulus in
  let is_low = function
    | Expr.BinOp (Lit (Int l), ILessThanEqual, x) -> is_v x && low l
    | Expr.BinOp (Lit (Int l), ILessThan, x) -> is_v x && low (Z.succ l)
    | _ -> false
  in
  let is_high = function
    | Expr.BinOp (x, ILessThan, Lit (Int u)) -> is_v x && high u
    | Expr.BinOp (x, ILessThanEqual, Lit (Int u)) -> is_v x && high (Z.succ u)
    | _ -> false
  in
  Engine.PFS.exists is_low pfs && Engine.PFS.exists is_high pfs

(** The sum [s] that [e] is the wrap of, for [e] of the form
    [(s + 2^64) mod 2^64] that [EXTERN_wrap_offset] writes, its literals added
    up or not. [e] is [s] wherever [s] lies in [\[0, 2^64)]. *)
let unwrapped = function
  | Expr.BinOp (d, IMod, Lit (Int m)) when Z.equal m modulus -> (
      match split_literal d with
      | _, c when Z.lt c modulus -> None
      | v, c when Z.equal c modulus -> Some v
      | v, c -> Some (Expr.Infix.( + ) (Expr.int_z (Z.sub c modulus)) v))
  | _ -> None
