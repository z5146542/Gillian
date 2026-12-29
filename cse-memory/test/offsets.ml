(* An offset against the pointer range: what the facts of the path answer by
   themselves ([Offset]), and the offset an access takes ([CseMemory.wrap]),
   which is the sum itself only where the path keeps it in the range. *)

open Gil_syntax
open Monadic
module Offset = Cse_memory.Cse_states.Offset
module CseMemory = Cse_memory.Cse_states.CseMemory

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then incr failures;
  Fmt.pr "%s %s@." (if b then "PASS" else "FAIL") name

let i = Expr.int
let o = Expr.LVar "#o"
let p = Expr.LVar "#p"
let m = Offset.modulus

(* 2^64 - k *)
let below k = Expr.int_z (Z.sub m (Z.of_int k))
let le a b = Expr.BinOp (a, ILessThanEqual, b)
let lt a b = Expr.BinOp (a, ILessThan, b)
let plus a b = Expr.BinOp (a, IPlus, b)
let wrap_of s = Expr.BinOp (s, IMod, Expr.int_z m)

(* the wrap of [o + k], its literals added up *)
let wrapped k = wrap_of (plus (Expr.int_z (Z.add m (Z.of_int k))) o)
let block = [ le (i 0) o; lt o (below 152) ]
let any_offset = [ le (i 0) o; lt o (below 0) ]

let path facts =
  let gamma = Engine.Type_env.init () in
  List.iter
    (fun x -> Engine.Type_env.update gamma x Type.IntType)
    [ "#o"; "#p" ];
  Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()

let () =
  let held facts e = Offset.held_in_range (Engine.PFS.of_list facts) e in
  check "a field below the block's bound" (held block (plus (i 144) o));
  check "... its literal on the right" (held block (plus o (i 144)));
  check "the offset itself" (held any_offset o);
  check "the last field that fits" (held block (plus (i 152) o));
  check "one past it is not held" (not (held block (plus (i 153) o)));
  check "a field with the pointer's own bound only is not held"
    (not (held any_offset (plus (i 8) o)));
  check "no lower bound" (not (held [ lt o (below 152) ] (plus (i 8) o)));
  check "no upper bound" (not (held [ le (i 0) o ] (plus (i 8) o)));
  check "a step back below the lower bound" (not (held block (plus (i (-1)) o)));
  check "a step back above it"
    (held [ le (i 8) o; lt o (below 0) ] (plus (i (-8)) o));
  check "strict and weak bounds"
    (held [ lt (i 7) o; le o (below 1) ] (plus (i (-8)) o));
  check "a weak upper bound at 2^64 is not enough"
    (not (held [ le (i 0) o; le o (below 0) ] o));
  check "the bounds of another offset" (not (held block (plus (i 8) p)))

let () =
  let is e s =
    match Offset.unwrapped e with
    | Some s' -> Expr.equal s s'
    | None -> false
  in
  check "the sum of a wrap" (is (wrapped 8) (plus (i 8) o));
  check "a wrap of a step back is left as it is"
    (Offset.unwrapped (wrapped (-8)) = None);
  check "... its literals not added up"
    (is (wrap_of (plus (plus o (i 8)) (Expr.int_z m))) (plus o (i 8)));
  check "a modulo with nothing added" (Offset.unwrapped (wrap_of o) = None);
  check "another modulus"
    (Offset.unwrapped (Expr.BinOp (plus (Expr.int_z m) o, IMod, i 256)) = None)

(* The one offset an access takes for [e], and that it asks nothing of the
   path. *)
let takes facts e =
  match Delayed.resolve ~curr_pc:(path facts) (CseMemory.wrap e) with
  | [ b ] when Expr.Set.is_empty (Branch.learned b) -> Some (Branch.value b)
  | _ -> None

let () =
  let taken name facts e s =
    check name
      (match takes facts e with
      | Some s' -> Expr.equal s s'
      | None -> false)
  in
  (* whether the answer is some wrap: a value that is no plain sum *)
  let stays name facts e =
    check name
      (match takes facts e with
      | Some (BinOp (_, IMod, Lit (Int k))) -> Z.equal k m
      | _ -> false)
  in
  let sum = plus (i 8) o in
  taken "an access takes the sum where it is in the range" block sum sum;
  stays "... and its wrap where it can pass 2^64" any_offset sum;
  taken "a wrap is its sum once the bound is known" block (wrapped 8) sum;
  taken "... and stays as it is while it is not" any_offset (wrapped 8)
    (wrapped 8);
  taken "... or where the sum is past 2^64"
    [ le (below 8) o; lt o (below 0) ]
    (wrapped 8) (wrapped 8);
  let through_p = [ le (i 0) o; le o p; lt p (below 152) ] in
  taken "a bound that follows from two facts keeps a sum plain" through_p sum
    sum;
  taken "... and leaves a wrap as it is, since the solver is not asked"
    through_p (wrapped 8) (wrapped 8)

let () =
  if !failures = 0 then Fmt.pr "@.%d passed.@." !checks
  else (
    Fmt.pr "@.%d failed of %d.@." !failures !checks;
    exit 1)
