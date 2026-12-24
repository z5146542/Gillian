(* The CSE block tree run against the Rocq development's checks:
   [bot_theories/ShapedTreeChecks.v] (runs A, B, C, E), [SymbolicFoldChecks.v]
   (traces 1-3, the partly owned parent, the extension's parent, the
   integer stack) and [FreeGapsChecks.v] (the gap reports), plus the cases the
   block adds: bounds, misses and errors, the bound cut, produce over owned
   memory, composition, export and fixes. Each check states the expected tree
   shape, outcome or report; every branch is resolved with the solver. *)

open Gil_syntax
open Monadic
module Sigs = Cse_memory.Cse_states.Sigs
module B = Cse_memory.Cse_states.BlockTree.Make_unsealed (Test_node)
module N = Test_node
module Chunk = Cse_memory.Chunk

let failures = ref 0
let checks = ref 0

let check name expected actual =
  incr checks;
  if String.equal expected actual then Fmt.pr "PASS %s@." name
  else (
    incr failures;
    Fmt.pr "FAIL %s@.  expected: %s@.  actual:   %s@." name expected actual)

let run ?(pfs = []) d =
  let curr_pc =
    Pc.make ~pfs:(Engine.PFS.of_list pfs) ~gamma:(Engine.Type_env.init ())
      ~matching:false ()
  in
  List.map Branch.value (Delayed.resolve ~curr_pc d)

let i = Expr.int

(* Gillian's printer, one line, integers without their [i] suffix. *)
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

let node_str = function
  | B.NotOwned Totally -> "NO"
  | NotOwned Partially -> "NP"
  | Owned n -> normalise (Fmt.to_to_string N.pp n)

let rec shape (t : B.tree) =
  let lo, hi = t.span in
  let r = Fmt.str "[%s,%s)" (e_str lo) (e_str hi) in
  match t.children with
  | None -> node_str t.node ^ r
  | Some (l, rr) ->
      Fmt.str "(%s%s %s %s)" (node_str t.node) r (shape l) (shape rr)

let state_str (s : B.t) =
  normalise
  @@ Fmt.str "bound=%s tree=%s"
       (match s.bound with
       | None -> "none"
       | Some b -> e_str b)
       (match s.root with
       | None -> "none"
       | Some t -> shape t)

let err_str e = normalise (Fmt.to_to_string B.pp_err_t e)

let res_str f = function
  | Ok x -> "ok " ^ f x
  | Error e -> "err " ^ err_str e

let one name = function
  | [ x ] -> x
  | l ->
      incr failures;
      Fmt.pr "FAIL %s: %d branches@." name (List.length l);
      List.hd l

let int_v n = Expr.EList [ Expr.string "int"; i n ]
let x = int_v 16909060 (* 0x01020304 *)
let alloc8 = one "alloc8" (run (B.alloc ~size:(i 8)))

let ok_state name r =
  match r with
  | Ok s -> s
  | Error e -> failwith (name ^ ": " ^ err_str e)

let leaf n lo hi = B.leaf n (i lo, i hi)
let single ch v lo hi = leaf (B.Owned (N.Single (ch, v))) lo hi

(* a parent holding its children's merge, unfolded *)
let branch l r = one "branch" (run (B.branch_no_fold ~left:l ~right:r))
let load s ch ofs = run (B.load s ~chunk:ch ~ofs)
let store s ch ofs v = run (B.store s ~chunk:ch ~ofs ~value:v)
let produce s p args = run (B.produce p s args)
let consume s p ins = run (B.consume p s ins)
let states l = String.concat " | " (List.map state_str l)

(* ShapedTreeChecks.v *)
let shaped_tree_checks () =
  check "alloc8 (alloc8_tree)" "bound=8 tree=U[0,8)" (state_str alloc8);
  (* run A: an int stored at 0, a short loaded at 2 *)
  let a1 =
    one "run A store" (store alloc8 Mint32 (i 0) x) |> ok_state "run A store"
  in
  check "run A store (run_A_store_tree)"
    "bound=8 tree=(B[4;3;2;1;u;u;u;u][0,8) S(int32,{{ \"int\", 16909060 \
     }})[0,4) U[4,8))"
    (state_str a1);
  let a2 = one "run A load" (load a1 Mint16unsigned (i 2)) in
  check "run A load (run_A_load)"
    "ok bound=8 tree=(B[4;3;2;1;u;u;u;u][0,8) (S(int32,{{ \"int\", 16909060 \
     }})[0,4) B[4;3][0,2) B[2;1][2,4)) U[4,8)) {{ \"int\", 258 }}"
    (res_str (fun (s, v) -> state_str s ^ " " ^ e_str v) a2);
  let a2 =
    match a2 with
    | Ok (s, _) -> s
    | Error _ -> a1
  in
  (* run B: a short at 2, then an int at 0, whose rotation folds twice *)
  let b1 = one "run B first" (load alloc8 Mint16unsigned (i 2)) in
  check "run B first (run_B_first_tree)"
    "ok bound=8 tree=(U[0,8) U[0,2) (U[2,8) U[2,4) U[4,8))) undefined"
    (res_str (fun (s, v) -> state_str s ^ " " ^ e_str v) b1);
  let b1 =
    match b1 with
    | Ok (s, _) -> s
    | Error _ -> alloc8
  in
  let b2 = one "run B" (load b1 Mint32 (i 0)) in
  check "run B (run_B_tree)" "ok bound=8 tree=(U[0,8) U[0,4) U[4,8)) undefined"
    (res_str (fun (s, v) -> state_str s ^ " " ^ e_str v) b2);
  (* run C: memmove(p + 4, p, 4) after run A *)
  let w = one "run C source" (run (B.load_subtree a2 ~lo:(i 0) ~hi:(i 4))) in
  check "run C source (run_C_source)"
    "ok (S(int32,{{ \"int\", 16909060 }})[0,4) B[4;3][0,2) B[2;1][2,4))"
    (res_str shape w);
  (match w with
  | Ok w ->
      let c = one "run C" (run (B.store_subtree a2 ~lo:(i 4) w)) in
      check "run C (run_C_tree)"
        "ok bound=8 tree=(B[4;3;2;1;4;3;2;1][0,8) (S(int32,{{ \"int\", \
         16909060 }})[0,4) B[4;3][0,2) B[2;1][2,4)) (S(int32,{{ \"int\", \
         16909060 }})[4,8) B[4;3][4,6) B[2;1][6,8)))"
        (res_str state_str c)
  | Error _ -> ());
  (* run E: an undefined int stored at 0 folds *)
  let e = one "run E" (store alloc8 Mint32 (i 0) (Expr.Lit Undefined)) in
  check "run E (run_E_tree)" "ok bound=8 tree=U[0,8)" (res_str state_str e)

(* SymbolicFoldChecks.v *)
let symbolic_fold_checks () =
  let a = Expr.LVar "a" and b = Expr.LVar "b" and c = Expr.LVar "c" in
  let t_stored =
    branch
      (branch (single "int16signed" a 0 2) (single "int16signed" b 2 4))
      (single "int32" c 4 8)
  in
  let s0 = { B.bound = Some (i 8); root = Some t_stored } in
  let s_a =
    one "consume a"
      (consume s0 (B.Node_pred Single) [ i 0; Expr.string "int16signed" ])
  in
  check "trace 1: consume a keeps (consume_a_keeps)"
    "ok bound=8 tree=(NP[0,8) (NP[0,4) NO[0,2) S(int16signed,b)[2,4)) \
     S(int32,c)[4,8)) [a]"
    (res_str
       (fun (s, outs) ->
         state_str s ^ " "
         ^ normalise (Fmt.str "%a" (Fmt.Dump.list Expr.pp) outs))
       s_a);
  let s_a =
    match s_a with
    | Ok (s, _) -> s
    | Error _ -> s0
  in
  let s_b =
    one "consume b"
      (consume s_a (B.Node_pred Single) [ i 2; Expr.string "int16signed" ])
  in
  check "trace 1: consume b folds (consume_b_folds)"
    "ok bound=8 tree=(NP[0,8) NO[0,4) S(int32,c)[4,8))"
    (res_str (fun (s, _) -> state_str s) s_b);
  let s_b =
    match s_b with
    | Ok (s, _) -> s
    | Error _ -> s0
  in
  let a' = Expr.LVar "a'" and b' = Expr.LVar "b'" in
  let s_a' =
    one "produce a'"
      (produce s_b (B.Node_pred Single) [ i 0; Expr.string "int16signed"; a' ])
  in
  check "trace 1: produce a' cuts (produce_a'_cuts)"
    "bound=8 tree=(NP[0,8) (NP[0,4) S(int16signed,a')[0,2) NO[2,4)) \
     S(int32,c)[4,8))"
    (state_str s_a');
  let s_b' =
    one "produce b'"
      (produce s_a' (B.Node_pred Single) [ i 2; Expr.string "int16signed"; b' ])
  in
  check "trace 1: produce b' rebuilds (produce_b'_rebuilds)"
    "bound=8 tree=(B[][0,8) (B[][0,4) S(int16signed,a')[0,2) \
     S(int16signed,b')[2,4)) S(int32,c)[4,8))"
    (state_str s_b');
  (* a parent over owned and unowned children *)
  let u =
    one "consume undef" (consume alloc8 (B.Node_pred Hole) [ i 0; i 4 ])
  in
  check "consume undef [0,4) (consume_undef_partial)"
    "ok bound=8 tree=(NP[0,8) NO[0,4) U[4,8))"
    (res_str (fun (s, _) -> state_str s) u);
  (* trace 2: two zero produces *)
  let z0 = one "produce bound" (produce (B.empty ()) B.Bounds_pred [ i 8 ]) in
  let z1 =
    one "produce zeros 1" (produce z0 (B.Node_pred Zeros) [ i 0; i 4 ])
  in
  check "trace 2: first zeros onto no tree" "bound=8 tree=Z[0,4)" (state_str z1);
  let ext =
    one "ext" (run (B.extend_if_needed (Option.get z1.root) (i 4, i 8)))
  in
  check "the extension's parent (ext_parent)" "(NP[0,8) Z[0,4) NO[4,8))"
    (shape ext);
  let z2 =
    one "produce zeros 2" (produce z1 (B.Node_pred Zeros) [ i 4; i 8 ])
  in
  check "trace 2: zeros fold (produce_zeros_folds)" "bound=8 tree=Z[0,8)"
    (state_str z2);
  (* trace 3: a read whose rotation folds *)
  let r1 = one "read short" (load z2 Mint16signed (i 2)) in
  check "trace 3: read short keeps (read_short_keeps)"
    "ok bound=8 tree=(Z[0,8) Z[0,2) (Z[2,8) Z[2,4) Z[4,8))) {{ \"int\", 0 }}"
    (res_str (fun (s, v) -> state_str s ^ " " ^ e_str v) r1);
  let r1 =
    match r1 with
    | Ok (s, _) -> s
    | Error _ -> z2
  in
  let r2 = one "read int" (load r1 Mint32 (i 0)) in
  check "trace 3: read int folds (read_int_folds)"
    "ok bound=8 tree=(Z[0,8) Z[0,4) Z[4,8))"
    (res_str (fun (s, _) -> state_str s) r2);
  (* the integer stack folds nothing *)
  N.folding := false;
  let k1 = one "int produce 1" (produce z0 (B.Node_pred Zeros) [ i 0; i 4 ]) in
  let k2 = one "int produce 2" (produce k1 (B.Node_pred Zeros) [ i 4; i 8 ]) in
  N.folding := true;
  check "integer stack keeps both (int_produce_zeros_keeps)"
    "bound=8 tree=(Z[0,8) Z[0,4) Z[4,8))" (state_str k2);
  (* the move's source across a midpoint (BlockTree.v sload_straddle) *)
  let s v lo hi = single "int32" (Expr.LVar v) lo hi in
  let t =
    {
      B.node = B.Owned N.Undef;
      span = (i 0, i 16);
      children =
        Some
          ( {
              node = Owned N.Undef;
              span = (i 0, i 8);
              children = Some (s "a" 0 4, s "b" 4 8);
            },
            {
              node = Owned N.Undef;
              span = (i 8, i 16);
              children = Some (s "c" 8 12, s "d" 12 16);
            } );
    }
  in
  let w =
    one "straddle"
      (run
         (B.load_subtree { bound = None; root = Some t } ~lo:(i 4) ~hi:(i 16)))
  in
  check "move source across a midpoint (sload_straddle)"
    "ok (B[][4,16) (B[][4,12) S(int32,b)[4,8) S(int32,c)[8,12)) \
     S(int32,d)[12,16))"
    (res_str shape w)

(* FreeGapsChecks.v *)
let report_str = function
  | Ok () -> "covered"
  | Error { Sigs.bound_missing; gaps } ->
      normalise
      @@ Fmt.str "%sgaps %a"
           (if bound_missing then "bound missing, " else "")
           (Fmt.Dump.list (Fmt.Dump.pair Expr.pp Expr.pp))
           gaps

let free_gaps_checks () =
  let n = Expr.LVar "n" in
  let f_tree =
    branch
      (leaf (NotOwned Totally) 0 2)
      (single "int16signed" (Expr.LVar "x") 2 4)
  in
  let cov s = String.concat " | " (List.map report_str (run (B.covered s))) in
  check "f, bound 8 (f_reading_8)" "gaps [(0, 2); (4, 8)]"
    (cov { bound = Some (i 8); root = Some f_tree });
  check "f, bound n (f_reading_n)" "gaps [(0, 2); (4, n)] | gaps [(0, 2)]"
    (cov { bound = Some n; root = Some f_tree });
  let g_tree = single "int32" (Expr.LVar "x") 0 4 in
  check "g, bound n (g_reading)" "covered | gaps [(4, n)]"
    (cov { bound = Some n; root = Some g_tree });
  check "no tree, bound n (fixed_reading)" "covered | gaps [(0, n)]"
    (cov { bound = Some n; root = None });
  let m_tree =
    branch (leaf (NotOwned Totally) 0 2) (leaf (Owned N.Undef) 2 4)
  in
  check "no bound (nobound_reading)" "bound missing, gaps [(0, 2)]"
    (cov { bound = None; root = Some m_tree });
  N.folding := false;
  let short v lo hi = single "int16signed" (Expr.LVar v) lo hi in
  let ij =
    branch
      (branch (short "x" 0 2) (leaf (NotOwned Totally) 2 4))
      (branch (leaf (NotOwned Totally) 4 6) (short "x" 6 8))
  in
  N.folding := true;
  check "neighbours in different subtrees (int_join)" "gaps [(2, 6)]"
    (cov { bound = Some (i 8); root = Some ij });
  (* a tree starting above 0, as a produce onto no tree leaves it *)
  let s4 =
    one "produce at 4"
      (produce
         { B.bound = Some (i 8); root = None }
         (B.Node_pred Single)
         [ i 4; Expr.string "int32"; x ])
  in
  check "produce onto no tree starts at the resource"
    "bound=8 tree=S(int32,{{ \"int\", 16909060 }})[4,8)" (state_str s4);
  check "a leading gap" "gaps [(0, 4)]" (cov s4);
  check "whole block covered" "covered"
    (cov { bound = Some (i 8); root = Some (leaf (Owned N.Undef) 0 8) });
  check "zero-size block covered" "covered"
    (cov { bound = Some (i 0); root = None })

(* The block's own cases. *)
let block_checks () =
  let res_s = res_str state_str in
  let empty = B.empty () in
  check "alloc 0" "bound=0 tree=none" (states (run (B.alloc ~size:(i 0))));
  check "alloc n: two branches" "bound=0 tree=none | bound=n tree=U[0,n)"
    (states (run (B.alloc ~size:(Expr.LVar "n"))));
  (* misses and their tags *)
  check "load, no bound, no tree: size miss"
    "err BlockTree.Make_unsealed.Missing_cells {reason = \
     BlockTree.Make_unsealed.Size; access = BlockTree.Make_unsealed.Load; ofs \
     = 0; chunk = int32}"
    (String.concat "|"
       (List.map (res_str (fun _ -> "")) (load empty Mint32 (i 0))));
  check "store, bound, no tree: cell miss" "Sigs.Miss"
    (String.concat "|"
       (List.map
          (function
            | Ok _ -> "ok"
            | Error e -> Fmt.to_to_string Sigs.pp_failure (B.classify e))
          (store { bound = Some (i 8); root = None } Mint32 (i 0) x)));
  check "misaligned"
    "err BlockTree.Make_unsealed.Misaligned {ofs = 2; chunk = int32}"
    (String.concat "|"
       (List.map (res_str (fun _ -> "")) (load alloc8 Mint32 (i 2))));
  check "out of bounds"
    "err BlockTree.Make_unsealed.Out_of_bounds {lo = 8; hi = 12}"
    (String.concat "|"
       (List.map (res_str (fun _ -> "")) (load alloc8 Mint32 (i 8))));
  (* a window outside the tree, no bound: extended, framed, missed; unchanged *)
  let s4 = { B.bound = None; root = Some (single "int32" x 4 8) } in
  check "load outside the tree misses (size)" "Sigs.Miss"
    (String.concat "|"
       (List.map
          (function
            | Ok _ -> "ok"
            | Error e -> Fmt.to_to_string Sigs.pp_failure (B.classify e))
          (load s4 Mint32 (i 0))));
  (* bounds *)
  check "produce a held bound vanishes" ""
    (states (produce alloc8 B.Bounds_pred [ i 8 ]));
  check "consume a bound not held misses" "Sigs.Miss"
    (String.concat "|"
       (List.map
          (function
            | Ok _ -> "ok"
            | Error e -> Fmt.to_to_string Sigs.pp_failure (B.classify e))
          (consume empty B.Bounds_pred [])));
  check "consume the bound" "ok bound=none tree=U[0,8) [8]"
    (String.concat "|"
       (List.map
          (res_str (fun (s, o) ->
               state_str s ^ " "
               ^ normalise (Fmt.str "%a" (Fmt.Dump.list Expr.pp) o)))
          (consume alloc8 B.Bounds_pred [])));
  (* the bound cut *)
  let t_tail =
    {
      B.bound = None;
      root = Some (branch (single "int32" x 0 4) (leaf (NotOwned Totally) 4 8));
    }
  in
  check "bound produced inside an unowned tail cuts it (cp_bounds_cut)"
    "bound=6 tree=(NP[0,6) S(int32,{{ \"int\", 16909060 }})[0,4) NO[4,6))"
    (states (produce t_tail B.Bounds_pred [ i 6 ]));
  check "bound produced inside owned memory vanishes" ""
    (states (produce t_tail B.Bounds_pred [ i 3 ]));
  check
    "bound n over a tail: fits, cut at the leaf boundary, or cut inside the \
     tail"
    "bound=n tree=(NP[0,8) S(int32,{{ \"int\", 16909060 }})[0,4) NO[4,8)) | \
     bound=n tree=S(int32,{{ \"int\", 16909060 }})[0,4) | bound=n \
     tree=(NP[0,n) S(int32,{{ \"int\", 16909060 }})[0,4) NO[4,n))"
    (states (produce t_tail B.Bounds_pred [ Expr.LVar "n" ]));
  (* produce over owned memory *)
  let s0 = { B.bound = Some (i 8); root = Some (single "int32" x 0 4) } in
  check "produce over an owned window vanishes" ""
    (states (produce s0 (B.Node_pred Single) [ i 0; Expr.string "int32"; x ]));
  let sp =
    {
      B.bound = Some (i 8);
      root =
        Some (branch (single "int16signed" x 0 2) (leaf (NotOwned Totally) 2 8));
    }
  in
  check "produce over a partly owned window vanishes" ""
    (states (produce sp (B.Node_pred Single) [ i 0; Expr.string "int32"; x ]));
  check "produce an empty window vanishes" ""
    (states (produce s0 (B.Node_pred Hole) [ i 4; i 4 ]));
  (* consume: a resource absent from the block misses, the last owned byte
     drops the tree *)
  check "consume the last resource drops the tree" "ok bound=8 tree=none"
    (String.concat "|"
       (List.map
          (res_str (fun (s, _) -> state_str s))
          (consume s0 (B.Node_pred Single) [ i 0; Expr.string "int32" ])));
  check "consume outside the tree misses" "Sigs.Miss"
    (String.concat "|"
       (List.map
          (function
            | Ok _ -> "ok"
            | Error e -> Fmt.to_to_string Sigs.pp_failure (B.classify e))
          (consume s0 (B.Node_pred Single) [ i 4; Expr.string "int32" ])));
  (* symbolic offsets: the descent's comparisons, with offsets non-negative *)
  let o = Expr.LVar "o" in
  let outcomes =
    run
      ~pfs:[ Expr.Infix.(Expr.zero_i <= o) ]
      (B.store alloc8 ~chunk:Mint32 ~ofs:o ~value:x)
  in
  check "store at a symbolic offset: misaligned, out of bounds, two in place"
    "err Misaligned | err Out_of_bounds | ok (B[][0,8) S(int32,{{ \"int\", \
     16909060 }})[0,(o + 4)) U[(o + 4),8)) | ok (B[][0,8) U[0,o) S(int32,{{ \
     \"int\", 16909060 }})[o,8))"
    (String.concat " | "
       (List.sort compare
          (List.map
             (function
               | Ok (s : B.t) -> "ok " ^ shape (Option.get s.root)
               | Error (B.Misaligned _) -> "err Misaligned"
               | Error (B.Out_of_bounds _) -> "err Out_of_bounds"
               | Error e -> "err " ^ err_str e)
             outcomes)));
  ignore res_s

let export_checks () =
  let a1 = one "store" (store alloc8 Mint32 (i 0) x) |> ok_state "store" in
  let asrts = B.assertions a1 in
  check "assertions"
    "bounds [] [8]; single [0; \"int32\"] [{{ \"int\", 16909060 }}]; hole [4; \
     8] []"
    (String.concat "; "
       (List.map
          (fun (p, ins, outs) ->
            normalise
            @@ Fmt.str "%s %a %a" (B.pred_to_str p) (Fmt.Dump.list Expr.pp) ins
                 (Fmt.Dump.list Expr.pp) outs)
          asrts));
  let back =
    List.fold_left
      (fun acc (p, ins, outs) ->
        Delayed.bind acc (fun s -> B.produce p s (ins @ outs)))
      (Delayed.return (B.empty ()))
      asrts
  in
  check "assertions produce back to the same state" (state_str a1)
    (states (run back));
  (* composition *)
  let s1 = { B.bound = Some (i 8); root = Some (single "int32" x 0 4) } in
  let s2 = { B.bound = None; root = Some (leaf (Owned N.Undef) 4 8) } in
  check "compose disjoint"
    "bound=8 tree=(B[4;3;2;1;u;u;u;u][0,8) S(int32,{{ \"int\", 16909060 \
     }})[0,4) U[4,8))"
    (states (run (B.compose s1 s2)));
  check "compose overlapping vanishes" "" (states (run (B.compose s1 s1)));
  check "compose two bounds vanishes" ""
    (states
       (run (B.compose { s1 with root = None } { s2 with bound = Some (i 8) })));
  (* fixes *)
  (* a fix as its atoms: a core predicate with its ins and the shape of its
     outs, each typed expression with its type, marked [!] when it does not
     occur in the fix's outs, and a fact, a formula typed at [BooleanType], as
     [fact] and the formula, each variable in it written [#x] *)
  let fixes e =
    let value_shape = function
      | Expr.EList [ Expr.Lit (String s); Expr.LVar _ ] -> Fmt.str "{{%s,#x}}" s
      | Expr.EList [ Expr.LVar _; Expr.LVar _ ] -> "{{#l,#o}}"
      | Expr.LVar _ -> "#xs"
      | e -> e_str e
    in
    List.map
      (fun fix ->
        let outs =
          List.concat_map
            (function
              | Gillian.Combinators.Fix.CorePred (_, _, outs) -> outs
              | Types _ -> [])
            fix
        in
        let occurs e =
          List.exists
            (fun o ->
              match e with
              | Expr.LVar x -> Gillian.Utils.Containers.SS.mem x (Expr.lvars o)
              | Expr.ALoc x -> Gillian.Utils.Containers.SS.mem x (Expr.alocs o)
              | _ -> false)
            outs
        in
        let typed e t =
          (match e with
          | Expr.ALoc _ -> "$l"
          | Expr.LVar _ -> "#"
          | _ -> "?")
          ^ ":" ^ Type.str t
          ^ if occurs e then "" else "!"
        in
        String.concat " * "
          (List.map
             (function
               | Gillian.Combinators.Fix.CorePred (p, ins, outs) ->
                   Fmt.str "%s %s %s" (B.pred_to_str p)
                     (String.concat "," (List.map e_str ins))
                     (String.concat "," (List.map value_shape outs))
               | Types tys ->
                   String.concat " "
                     (List.map
                        (fun (e, t) ->
                          match (e, t) with
                          | (Expr.ALoc _ | Expr.LVar _), _ -> typed e t
                          | _, Type.BooleanType ->
                              let named =
                                Gillian.Utils.Containers.SS.fold
                                  (fun x e ->
                                    Expr.subst_expr_for_expr
                                      ~to_subst:(Expr.LVar x)
                                      ~subst_with:(Expr.LVar "#x") e)
                                  (Expr.lvars e) e
                              in
                              "fact " ^ e_str named
                          | _ -> typed e t)
                        tys))
             fix))
      (B.get_fixes e)
    |> String.concat " / "
  in
  check "fixes: int32 load"
    "single 0,\"int32\" {{int,#x}} * #:Int * fact ((-2147483648 i<= #x) and \
     (#x i< 2147483648))"
    (fixes
       (Missing_cells
          { reason = Cell; access = Load; ofs = i 0; chunk = Mint32 }));
  check "fixes: int64 load (pointer or integer)"
    "single 0,\"int64\" {{#l,#o}} * #:Obj #:Int / single 0,\"int64\" \
     {{long,#x}} * #:Int * fact ((-9223372036854775808 i<= #x) and (#x i< \
     9223372036854775808))"
    (fixes
       (Missing_cells
          { reason = Size; access = Load; ofs = i 0; chunk = Mint64 }));
  check "fixes: ptr load (pointer or integer)"
    "single 0,\"ptr\" {{#l,#o}} * #:Obj #:Int / single 0,\"ptr\" {{long,#x}} * \
     #:Int * fact ((-9223372036854775808 i<= #x) and (#x i< \
     9223372036854775808))"
    (fixes
       (Missing_cells { reason = Cell; access = Load; ofs = i 0; chunk = Mptr }));
  check "fixes: float64 load" "single 0,\"float64\" {{float,#x}} * #:Num"
    (fixes
       (Missing_cells
          { reason = Cell; access = Load; ofs = i 0; chunk = Mfloat64 }));
  check "fixes: int32 store (value or undefined)"
    "single 4,\"int32\" {{int,#x}} * #:Int * fact ((-2147483648 i<= #x) and \
     (#x i< 2147483648)) / hole 4,8 "
    (fixes
       (Missing_cells
          { reason = Cell; access = Store; ofs = i 4; chunk = Mint32 }));
  check "fixes: move window"
    "hole 0,4  / array 0,4,\"int8unsigned\" #xs * #:List"
    (fixes (Missing_window { lo = i 0; hi = i 4 }));
  check "no fix for an abort or an error" ""
    (fixes (Abort "x") ^ fixes (Out_of_bounds { lo = i 0; hi = i 4 }))

(* Every window of a 16-byte tree of depth 3, framed keeping nodes and
   replacing the window: the frame answers the window with its span and its
   bytes, and the tree after is contiguous and holds the same bytes, the
   window's replaced by the replacement's. Windows straddling a midpoint
   inside a straddling window exercise rotations within rotations. *)
let all_windows_checks ~fold =
  N.folding := fold;
  let bytes_of (t : B.tree) =
    let rec go (t : B.tree) acc =
      match t.children with
      | Some (l, r) -> go l (go r acc)
      | None -> (
          let lo, hi = t.span in
          match (N.lit lo, N.lit hi, t.node) with
          | Some lo, Some hi, Owned n -> (
              match N.to_bytes n (hi - lo) with
              | Some bs -> bs @ acc
              | None -> failwith "bytes")
          | Some lo, Some hi, NotOwned _ ->
              List.init (hi - lo) (fun _ -> N.U) @ acc
          | _ -> failwith "symbolic span")
    in
    go t []
  in
  let rec contiguous (t : B.tree) =
    match t.children with
    | None -> true
    | Some (l, r) ->
        Expr.equal (fst l.span) (fst t.span)
        && Expr.equal (snd l.span) (fst r.span)
        && Expr.equal (snd r.span) (snd t.span)
        && contiguous l && contiguous r
  in
  let leaves =
    List.init 8 (fun k ->
        leaf
          (Owned (N.Bytes [ N.B ((2 * k) + 1); N.B ((2 * k) + 2) ]))
          (2 * k)
          ((2 * k) + 2))
  in
  let rec build = function
    | [ t ] -> t
    | l ->
        let rec pairs = function
          | a :: b :: r -> branch a b :: pairs r
          | r -> r
        in
        build (pairs l)
  in
  let t = build leaves in
  let original = bytes_of t in
  let slice lo hi l = List.filteri (fun k _ -> k >= lo && k < hi) l in
  let bad = ref [] in
  for lo = 0 to 15 do
    for hi = lo + 1 to 16 do
      let window = (i lo, i hi) in
      (match run (B.frame_range ~rp:Keep t window) with
      | [ Ok (w, t') ] ->
          if
            not
              (Expr.equal (fst w.span) (i lo)
              && Expr.equal (snd w.span) (i hi)
              && bytes_of w = slice lo hi original
              && bytes_of t' = original
              && contiguous t' && contiguous w)
          then bad := Fmt.str "keep [%d,%d)" lo hi :: !bad
      | _ -> bad := Fmt.str "keep [%d,%d): not one ok branch" lo hi :: !bad);
      let rp =
        B.Merge
          (fun w ->
            leaf (NotOwned Totally)
              (Option.get (N.lit (fst w.span)))
              (Option.get (N.lit (snd w.span))))
      in
      match run (B.frame_range ~rp t window) with
      | [ Ok (w, t') ] ->
          let expected =
            List.mapi (fun k b -> if k >= lo && k < hi then N.U else b) original
          in
          if
            not
              (bytes_of w = slice lo hi original
              && bytes_of t' = expected
              && contiguous t')
          then bad := Fmt.str "merge [%d,%d)" lo hi :: !bad
      | _ -> bad := Fmt.str "merge [%d,%d): not one ok branch" lo hi :: !bad
    done
  done;
  N.folding := true;
  check
    (Fmt.str "all 136 windows of a depth-3 tree, folding %b" fold)
    ""
    (String.concat ", " (List.rev !bad))

let () =
  all_windows_checks ~fold:false;
  all_windows_checks ~fold:true;
  shaped_tree_checks ();
  symbolic_fold_checks ();
  free_gaps_checks ();
  block_checks ();
  export_checks ();
  Fmt.pr "@.%d checks, %d failures@." !checks !failures;
  if !failures > 0 then exit 1
