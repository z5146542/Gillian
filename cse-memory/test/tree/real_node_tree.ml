(* The CSE block tree over the real node ([Cse_memory.Cse_states.PointerNode]), as
   the library builds them: the traces of [bot_theories/ShapedTreeChecks.v]
   and [SymbolicFoldChecks.v], with each tree's shape and the node kinds at
   its nodes checked, plus splits at symbolic positions and zeros of symbolic
   width. Every branch is resolved with the solver. With [-show] the outcomes
   are printed instead of checked. *)

open Gil_syntax
open Monadic
module Node = Cse_memory.Cse_states.PointerNode
module B = Cse_memory.Cse_states.BlockTree.Make_unsealed (Node)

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

(* Gillian's printer on one line, integers without their [i] suffix *)
let normalise s =
  let s =
    String.map
      (function
        | '\n' -> ' '
        | c -> c)
      s
  in
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let is_digit c = c >= '0' && c <= '9' in
  let is_word c =
    is_digit c || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
  in
  String.iteri
    (fun k c ->
      if c = ' ' && k > 0 && s.[k - 1] = ' ' then ()
      else if
        c = 'i' && k > 0
        && is_digit s.[k - 1]
        && (k + 1 >= n || not (is_word s.[k + 1]))
      then ()
      else if
        c = 'i' && k + 1 < n && s.[k + 1] = '+' && k > 0 && s.[k - 1] = ' '
      then ()
      else Buffer.add_char b c)
    s;
  Buffer.contents b

let e_str e = normalise (Fmt.str "%a" Expr.pp e)
let i = Expr.int

(* [ints]: logical variables known to be integers, as a fix's type facts
   make them *)
let run ?(pfs = []) ?(ints = []) d =
  let gamma = Engine.Type_env.init () in
  List.iter (fun v -> Engine.Type_env.update gamma v IntType) ints;
  let curr_pc =
    Pc.make ~pfs:(Engine.PFS.of_list pfs) ~gamma ~matching:false ()
  in
  List.map Branch.value (Delayed.resolve ~curr_pc d)

(* a node by its kind: Z zeros, U undefined, S/A a single or an array at a
   chunk, a merge as its two sides *)
let rec kind (n : Node.t) =
  match n with
  | Zeros -> "Z"
  | Undef -> "U"
  | Single { chunk; _ } -> "S" ^ Cse_memory.Chunk.to_string chunk
  | Array { chunk; _ } -> "A" ^ Cse_memory.Chunk.to_string chunk
  | Sliced { chunk; from; len; _ } ->
      Fmt.str "B%s[%d,%d)" (Cse_memory.Chunk.to_string chunk) from (from + len)
  | Merged { left; right; _ } -> "(" ^ kind left ^ "|" ^ kind right ^ ")"

let node_str = function
  | B.NotOwned Totally -> "NO"
  | NotOwned Partially -> "NP"
  | Owned n -> kind n

let rec shape (t : B.tree) =
  let lo, hi = t.span in
  let r = Fmt.str "[%s,%s)" (e_str lo) (e_str hi) in
  match t.children with
  | None -> node_str t.node ^ r
  | Some (l, rr) ->
      Fmt.str "(%s%s %s %s)" (node_str t.node) r (shape l) (shape rr)

let state_str (s : B.t) =
  Fmt.str "bound=%s tree=%s"
    (match s.bound with
    | None -> "none"
    | Some b -> e_str b)
    (match s.root with
    | None -> "none"
    | Some t -> shape t)

let err_str e = normalise (Fmt.to_to_string B.pp_err_t e)

let outcome f = function
  | Ok x -> "ok " ^ f x
  | Error e -> "err " ^ err_str e

let outcomes f l = String.concat " | " (List.map (outcome f) l)
let states l = String.concat " | " (List.map state_str l)
let with_value (s, v) = state_str s ^ " " ^ e_str v

let oks l =
  List.filter_map
    (function
      | Ok x -> Some x
      | Error _ -> None)
    l

let one name = function
  | [ x ] -> x
  | l -> failwith (Fmt.str "%s: %d branches" name (List.length l))

let x = Expr.EList [ Expr.string "int"; i 16909060 ] (* 0x01020304 *)
let alloc8 = one "alloc8" (run (B.alloc ~size:(i 8)))
let load ?pfs s ch ofs = run ?pfs (B.load s ~chunk:ch ~ofs)
let store ?pfs s ch ofs v = run ?pfs (B.store s ~chunk:ch ~ofs ~value:v)

let produce_all ?ints s l =
  run ?ints
    (List.fold_left
       (fun acc (p, args) -> Delayed.bind acc (fun s -> B.produce p s args))
       (Delayed.return s) l)

let consume s p ins = run (B.consume p s ins)
let single_args ofs ch v = [ ofs; Expr.string ch; v ]
let ivar v = Expr.EList [ Expr.string "int"; Expr.LVar v ]

(* ShapedTreeChecks.v, runs A, B, C, E *)
let shaped_tree_checks () =
  check "alloc8 (alloc8_tree)" "bound=8 tree=U[0,8)" (state_str alloc8);
  let a1 = oks (store alloc8 Mint32 (i 0) x) |> one "run A store" in
  check "run A store (run_A_store_tree)"
    "bound=8 tree=(Aint32[0,8) Sint32[0,4) U[4,8))" (state_str a1);
  let a2 = load a1 Mint16unsigned (i 2) in
  check "run A load: x's upper bytes (run_A_load)"
    "ok bound=8 tree=(Aint32[0,8) (Sint32[0,4) Aint8unsigned[0,2) \
     Aint8unsigned[2,4)) U[4,8)) {{ \"int\", 258 }}"
    (outcomes with_value a2);
  let a2 =
    match a2 with
    | [ Ok (s, _) ] -> s
    | _ -> a1
  in
  let b1 = load alloc8 Mint16unsigned (i 2) in
  check "run B first (run_B_first_tree)"
    "ok bound=8 tree=(U[0,8) U[0,2) (U[2,8) U[2,4) U[4,8))) undefined"
    (outcomes with_value b1);
  let b1 =
    match b1 with
    | [ Ok (s, _) ] -> s
    | _ -> alloc8
  in
  check "run B (run_B_tree)" "ok bound=8 tree=(U[0,8) U[0,4) U[4,8)) undefined"
    (outcomes with_value (load b1 Mint32 (i 0)));
  let w = run (B.load_subtree a2 ~lo:(i 0) ~hi:(i 4)) in
  check "run C source (run_C_source)"
    "ok (Sint32[0,4) Aint8unsigned[0,2) Aint8unsigned[2,4))" (outcomes shape w);
  (match w with
  | [ Ok w ] ->
      check
        "run C (run_C_tree): x travels with its halves, the root an int32 array"
        "ok bound=8 tree=(Aint32[0,8) (Sint32[0,4) Aint8unsigned[0,2) \
         Aint8unsigned[2,4)) (Sint32[4,8) Aint8unsigned[4,6) \
         Aint8unsigned[6,8)))"
        (outcomes state_str (run (B.store_subtree a2 ~lo:(i 4) w)))
  | _ -> check "run C" "one payload" "no payload");
  check "run E: an undefined store folds (run_E_tree)" "ok bound=8 tree=U[0,8)"
    (outcomes state_str (store alloc8 Mint32 (i 0) (Expr.Lit Undefined)))

(* SymbolicFoldChecks.v *)
let symbolic_fold_checks () =
  (* trace 1: the stores' tree [(a | b) | c], built by produce *)
  let stored =
    produce_all ~ints:[ "a"; "b"; "c" ] (B.empty ())
      [
        (B.Bounds_pred, [ i 8 ]);
        (B.Node_pred Single, single_args (i 4) "int32" (ivar "c"));
        (B.Node_pred Single, single_args (i 0) "int16signed" (ivar "a"));
        (B.Node_pred Single, single_args (i 2) "int16signed" (ivar "b"));
      ]
  in
  check "trace 1: the stores' tree"
    "bound=8 tree=((Aint16signed|Sint32)[0,8) (Aint16signed[0,4) \
     Sint16signed[0,2) Sint16signed[2,4)) Sint32[4,8))"
    (states stored);
  let stored = one "stored" stored in
  let s_a =
    consume stored (B.Node_pred Single) [ i 0; Expr.string "int16signed" ]
  in
  check "trace 1: consume a keeps (consume_a_keeps)"
    "ok bound=8 tree=(NP[0,8) (NP[0,4) NO[0,2) Sint16signed[2,4)) Sint32[4,8))"
    (outcomes (fun (s, _) -> state_str s) s_a);
  let s_a =
    match s_a with
    | [ Ok (s, _) ] -> s
    | _ -> stored
  in
  let s_b =
    consume s_a (B.Node_pred Single) [ i 2; Expr.string "int16signed" ]
  in
  check "trace 1: consume b folds (consume_b_folds)"
    "ok bound=8 tree=(NP[0,8) NO[0,4) Sint32[4,8))"
    (outcomes (fun (s, _) -> state_str s) s_b);
  let s_b =
    match s_b with
    | [ Ok (s, _) ] -> s
    | _ -> stored
  in
  let s_a' =
    produce_all ~ints:[ "a'" ] s_b
      [ (B.Node_pred Single, single_args (i 0) "int16signed" (ivar "a'")) ]
  in
  check "trace 1: produce a' cuts (produce_a'_cuts)"
    "bound=8 tree=(NP[0,8) (NP[0,4) Sint16signed[0,2) NO[2,4)) Sint32[4,8))"
    (states s_a');
  let s_b' =
    produce_all ~ints:[ "b'" ] (one "a'" s_a')
      [ (B.Node_pred Single, single_args (i 2) "int16signed" (ivar "b'")) ]
  in
  check "trace 1: produce b' rebuilds (produce_b'_rebuilds)"
    "bound=8 tree=((Aint16signed|Sint32)[0,8) (Aint16signed[0,4) \
     Sint16signed[0,2) Sint16signed[2,4)) Sint32[4,8))"
    (states s_b');
  check "consume undef [0,4): a partly owned parent (consume_undef_partial)"
    "ok bound=8 tree=(NP[0,8) NO[0,4) U[4,8))"
    (outcomes
       (fun (s, _) -> state_str s)
       (consume alloc8 (B.Node_pred Hole) [ i 0; i 4 ]));
  (* trace 2 *)
  let z1 =
    produce_all (B.empty ())
      [ (B.Bounds_pred, [ i 8 ]); (B.Node_pred Zeros, [ i 0; i 4 ]) ]
  in
  check "trace 2: the first zeros" "bound=8 tree=Z[0,4)" (states z1);
  let ext =
    run (B.extend_if_needed (Option.get (one "z1" z1).root) (i 4, i 8))
  in
  check "the extension's parent (ext_parent)" "(NP[0,8) Z[0,4) NO[4,8))"
    (String.concat " | " (List.map shape ext));
  let z2 = produce_all (one "z1" z1) [ (B.Node_pred Zeros, [ i 4; i 8 ]) ] in
  check "trace 2: zeros fold (produce_zeros_folds)" "bound=8 tree=Z[0,8)"
    (states z2);
  (* trace 3 *)
  let r1 = load (one "z2" z2) Mint16signed (i 2) in
  check "trace 3: read short keeps (read_short_keeps)"
    "ok bound=8 tree=(Z[0,8) Z[0,2) (Z[2,8) Z[2,4) Z[4,8))) {{ \"int\", 0 }}"
    (outcomes with_value r1);
  let r1 =
    match r1 with
    | [ Ok (s, _) ] -> s
    | _ -> one "z2" z2
  in
  check "trace 3: read int folds (read_int_folds)"
    "ok bound=8 tree=(Z[0,8) Z[0,4) Z[4,8)) {{ \"int\", 0 }}"
    (outcomes with_value (load r1 Mint32 (i 0)))

(* What the test node declined: splits at symbolic positions, zeros of
   symbolic width. Steps that depend on what an earlier step learned run as one
   computation, so the path condition carries over. *)
let symbolic_checks () =
  let o = Expr.LVar "o" and n = Expr.LVar "n" in
  (* a byte read at a symbolic offset inside a stored int: the cuts at [o] and
     [o + 1] take [split]'s three cases (o = 0, o + 1 = 4, two cuts), the last
     one per residue of [o]; each branch reads x's byte at [o],
     little-endian *)
  let a1 = oks (store alloc8 Mint32 (i 0) x) |> one "store x" in
  check "a byte of x at a symbolic offset in [0,4)"
    "ok bound=8 tree=(Aint32[0,8) (Sint32[0,4) Sint8unsigned[0,(o + 1)) \
     Aint8unsigned[(o + 1),4)) U[4,8)) {{ \"int\", 4 }} | ok bound=8 \
     tree=(Aint32[0,8) (Sint32[0,4) Aint8unsigned[0,o) Sint8unsigned[o,4)) \
     U[4,8)) {{ \"int\", 1 }} | ok bound=8 tree=(Aint32[0,8) (Sint32[0,4) \
     Sint8unsigned[0,o) (Aint8unsigned[o,4) Sint8unsigned[o,(o + 1)) \
     Aint8unsigned[(o + 1),4))) U[4,8)) {{ \"int\", 3 }} | ok bound=8 \
     tree=(Aint32[0,8) (Sint32[0,4) Aint8unsigned[0,o) (Aint8unsigned[o,4) \
     Sint8unsigned[o,(o + 1)) Aint8unsigned[(o + 1),4))) U[4,8)) {{ \"int\", 2 \
     }}"
    (outcomes with_value
       (load
          ~pfs:[ Expr.Infix.(Expr.zero_i <= o); Expr.Infix.(o < i 4) ]
          a1 Mint8unsigned o));
  (* a store at a symbolic offset into undefined memory *)
  check
    "a store at a symbolic offset: in place at 0 or 4, out of bounds, \
     misaligned"
    "ok bound=8 tree=(Aint32[0,8) Sint32[0,(o + 4)) U[(o + 4),8)) | ok bound=8 \
     tree=(Aint32[0,8) U[0,o) Sint32[o,8)) | err \
     BlockTree.Make_unsealed.Out_of_bounds {lo = o; hi = (o + 4)} | err \
     BlockTree.Make_unsealed.Misaligned {ofs = o; chunk = int32}"
    (outcomes state_str
       (store ~pfs:[ Expr.Infix.(Expr.zero_i <= o) ] alloc8 Mint32 o x));
  (* a block of symbolic size, then a store at 0, which cuts its leaf at 4; the
     root joins the [int] and the undefined tail into one run where the tail's
     width divides 4, and keeps them side by side otherwise *)
  check "a store at 0 into a block of symbolic size"
    "err BlockTree.Make_unsealed.Out_of_bounds {lo = 0; hi = 4} | ok bound=n \
     tree=Sint32[0,n) | ok bound=n tree=(Aint32[0,n) Sint32[0,4) U[4,n)) | ok \
     bound=n tree=((Sint32|U)[0,n) Sint32[0,4) U[4,n)) | err \
     BlockTree.Make_unsealed.Out_of_bounds {lo = 0; hi = 4}"
    (outcomes state_str
       (run
          (Delayed.bind (B.alloc ~size:n) (fun s ->
               B.store s ~chunk:Mint32 ~ofs:(i 0) ~value:x))));
  (* zeros of symbolic width: an int read at 0 misses when the zeros end
     before 4 (the window is padded, framed and found not owned), reads the
     leaf when it ends at 4, and cuts it otherwise; the consume that follows
     takes the whole run back *)
  let read_then_consume =
    let open Delayed.Syntax in
    let* s = B.produce (B.Node_pred Zeros) (B.empty ()) [ i 0; n ] in
    let* r = B.load s ~chunk:Mint32 ~ofs:(i 0) in
    match r with
    | Error e -> Delayed.return ("load " ^ outcome (fun _ -> "") (Error e))
    | Ok (s, v) ->
        let+ c = B.consume (B.Node_pred Zeros) s [ i 0; n ] in
        Fmt.str "read %s from %s, consume %s" (e_str v) (state_str s)
          (outcome (fun (s, _) -> state_str s) c)
  in
  check "zeros of symbolic width: read at 0, then consumed whole"
    "load err BlockTree.Make_unsealed.Missing_cells {reason = \
     BlockTree.Make_unsealed.Size; access = BlockTree.Make_unsealed.Load; ofs \
     = 0; chunk = int32} | read {{ \"int\", 0 }} from bound=none tree=Z[0,n), \
     consume ok bound=none tree=none | read {{ \"int\", 0 }} from bound=none \
     tree=(Z[0,n) Z[0,4) Z[4,n)), consume ok bound=none tree=none"
    (String.concat " | " (run read_then_consume));
  check "zeros [0,4) and [4,n) fold into one leaf" "bound=none tree=Z[0,n)"
    (states
       (produce_all (B.empty ())
          [ (B.Node_pred Zeros, [ i 0; i 4 ]); (B.Node_pred Zeros, [ i 4; n ]) ]));
  let z8 =
    produce_all (B.empty ()) [ (B.Node_pred Zeros, [ i 0; i 8 ]) ] |> one "z8"
  in
  check "a byte of zeros at a symbolic offset"
    "ok bound=none tree=(Z[0,8) Z[0,(o + 1)) Z[(o + 1),8)) {{ \"int\", 0 }} | \
     ok bound=none tree=(Z[0,8) Z[0,o) Z[o,8)) {{ \"int\", 0 }} | ok \
     bound=none tree=(Z[0,8) Z[0,o) (Z[o,8) Z[o,(o + 1)) Z[(o + 1),8))) {{ \
     \"int\", 0 }}"
    (outcomes with_value
       (load
          ~pfs:[ Expr.Infix.(Expr.zero_i <= o); Expr.Infix.(o < i 8) ]
          z8 Mint8unsigned o))

(* the node at pointers knows no capability's chunk *)
let capability_chunk_checks () =
  let act name action args =
    check name "err (BlockTree.Make_unsealed.Unknown_chunk \"cap16\")"
      (outcomes state_str
         (run
            (Delayed.map (B.execute_action action alloc8 args) (Result.map fst))))
  in
  act "a load at a capability's chunk" B.Load_action
    [ Expr.string "cap16"; i 0 ];
  act "a store at a capability's chunk" B.Store_action
    [ Expr.string "cap16"; i 0; x ];
  check "a resource at a capability's chunk" "false"
    (string_of_bool
       (Option.is_some
          (Node.rm_hi Single ~lo:(i 0) ~ins:[ Expr.string "cap16" ])))

let () =
  shaped_tree_checks ();
  symbolic_fold_checks ();
  symbolic_checks ();
  capability_chunk_checks ();
  Fmt.pr "@.%d checks, %d failures@." !checks !failures;
  if !failures > 0 then exit 1
