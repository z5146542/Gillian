(* The validity queries over the port's block stack, as the library builds it
   (the free override over the permission layer over the tree over the real
   node): CompCert's [valid_pointer] and [weak_valid_pointer] on a block whose
   bound is held, on one whose bound is not held but whose tree holds the byte
   at the offset or the one before it, and on a freed block. Every branch is
   resolved with the solver. With [-show] the answers are printed instead of
   checked. *)

open Gil_syntax
open Monadic
module Sigs = C3gil_lib.Cse_states.Sigs
module Node = C3gil_lib.Cse_states.Node
module Block = C3gil_lib.Cse_states.BlockTree.Make (Node)
module Perm = C3gil_lib.Cse_states.PermLayer.Make (Block)
module E = C3gil_lib.Cse_states.FreeOverride.Make (Perm)

let show_mode = Array.exists (String.equal "-show") Sys.argv
let failures = ref 0
let checks = ref 0

let check name expected actual =
  incr checks;
  if show_mode then Fmt.pr "%s@.  %s@." name actual
  else if String.equal expected actual then Fmt.pr "PASS %s@." name
  else (
    incr failures;
    Fmt.pr "FAIL %s@.  expected: %s@.  actual:   %s@." name expected actual)

let i = Expr.int
let lv x = Expr.LVar x

let run ?(pfs = []) ?(ints = []) d =
  let gamma = Engine.Type_env.init () in
  List.iter (fun v -> Engine.Type_env.update gamma v IntType) ints;
  let curr_pc =
    Pc.make ~pfs:(Engine.PFS.of_list pfs) ~gamma ~matching:false ()
  in
  List.map Branch.value (Delayed.resolve ~curr_pc d)

let pred s = Option.get (E.pred_from_str s)
let action s = Option.get (E.action_from_str s)
let int_v n = Expr.EList [ Expr.string "int"; n ]
let long_v n = Expr.EList [ Expr.string "long"; n ]

(* a block built by producing the resources in order, in one branch *)
let block ?pfs ?ints l =
  let d =
    List.fold_left
      (fun acc (p, args) ->
        Delayed.bind acc (fun s -> E.produce (pred p) s args))
      (Delayed.return (E.empty ()))
      l
  in
  match run ?pfs ?ints d with
  | [ s ] -> s
  | l -> failwith (Fmt.str "block: %d branches" (List.length l))

let single ofs ch v = ("single", [ ofs; Expr.string ch; v ])

(* an answer: the value, or how the query failed *)
let answer = function
  | Ok (_, [ v ]) -> Fmt.str "%a" Expr.pp v
  | Ok (_, vs) -> Fmt.str "ok %a" (Fmt.Dump.list Expr.pp) vs
  | Error e -> (
      match E.classify e with
      | Sigs.Miss -> "miss"
      | Sigs.Error -> "error"
      | Sigs.Abort -> "abort")

(* the answers of every branch, sorted, so that the order the solver explores
   them in does not matter *)
let query ?pfs ?ints s ~weak ofs =
  let a = action (if weak then "weakvalidpointer" else "validpointer") in
  run ?pfs ?ints (E.execute_action a s [ ofs ])
  |> List.map answer |> List.sort compare |> String.concat " | "

let () =
  (* the bound not held: an int32 at [4, 8) *)
  let s = block [ single (i 4) "int32" (int_v (i 5)) ] in
  check "owned byte: valid at 4" "true" (query s ~weak:false (i 4));
  check "owned byte: valid at 7" "true" (query s ~weak:false (i 7));
  check "owned byte: weakly valid at 4" "true" (query s ~weak:true (i 4));
  check "byte before: weakly valid at 8" "true" (query s ~weak:true (i 8));
  check "byte before: not for the strict test at 8" "miss"
    (query s ~weak:false (i 8));
  check "neither: valid at 3" "miss" (query s ~weak:false (i 3));
  check "neither: weakly valid at 3" "miss" (query s ~weak:true (i 3));
  check "neither: weakly valid at 9" "miss" (query s ~weak:true (i 9));
  (* a gap [4, 8) between two owned int32s *)
  let g =
    block
      [ single (i 0) "int32" (int_v (i 1)); single (i 8) "int32" (int_v (i 2)) ]
  in
  check "a gap in the tree: valid at 5" "miss" (query g ~weak:false (i 5));
  check "a gap in the tree: weakly valid at 4, the byte before owned" "true"
    (query g ~weak:true (i 4));
  check "a gap in the tree: valid at 9" "true" (query g ~weak:false (i 9));
  (* undefined bytes are held too: validity is about the byte, not its value *)
  let u = block [ ("hole", [ i 4; i 8 ]) ] in
  check "undefined bytes held: valid at 5" "true" (query u ~weak:false (i 5));
  (* the bound held: the answer is the bound's, as before *)
  let b = block [ ("bounds", [ i 16 ]); single (i 4) "int32" (int_v (i 5)) ] in
  check "bound owned: valid at 0, a byte not held" "true"
    (query b ~weak:false (i 0));
  check "bound owned: valid at 20" "false" (query b ~weak:false (i 20));
  check "bound owned: weakly valid at 16" "true" (query b ~weak:true (i 16));
  (* a freed block is valid nowhere, and the empty block misses *)
  let f = block [ ("freed", []) ] in
  check "freed: valid at 4" "false" (query f ~weak:false (i 4));
  check "freed: weakly valid at 0" "false" (query f ~weak:true (i 0));
  check "empty block: valid at 0" "miss" (query (E.empty ()) ~weak:false (i 0));
  (* a symbolic offset: an int64 at [#o, #o + 8), #o a multiple of 8 *)
  let o = lv "#o" in
  let pfs = Expr.Infix.[ Expr.zero_i <= o; Expr.imod o (i 8) == Expr.zero_i ] in
  let ints = [ "#o" ] in
  let so = block ~pfs ~ints [ single o "int64" (long_v (i 7)) ] in
  check "symbolic: valid at #o, one branch" "true"
    (query ~pfs ~ints so ~weak:false o);
  check "symbolic: valid at #o + 3" "true"
    (query ~pfs ~ints so ~weak:false Expr.Infix.(o + i 3));
  check "symbolic: weakly valid at #o + 8" "true"
    (query ~pfs ~ints so ~weak:true Expr.Infix.(o + i 8));
  check "symbolic: not valid at #o + 8" "miss"
    (query ~pfs ~ints so ~weak:false Expr.Infix.(o + i 8));
  (* a symbolic offset into the tree with a gap: one branch per piece *)
  let k = lv "#k" in
  let pfs = Expr.Infix.[ Expr.zero_i <= k; k < i 12 ] in
  check "symbolic offset over a gap: owned, gap, owned" "miss | true | true"
    (query ~pfs ~ints:[ "#k" ] g ~weak:false k)

let () =
  Fmt.pr "@.%d checks, %d failures@." !checks !failures;
  if !failures > 0 then exit 1
