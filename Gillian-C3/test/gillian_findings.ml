(* Four behaviours of Gillian met while porting the CSE node layer and the
   bounded integers, each as the smallest program over GillianCore alone that
   shows it.
   Each prints what Gillian answers and what one would expect, and its
   comment says why it is believed to be a bug.

   Build and run (not part of runtest):
     dune build ./Gillian-C3/test/gillian_findings.exe
     ./_build/default/Gillian-C3/test/gillian_findings.exe
   Seen on Gillian [9f4297c6]. *)

open Gil_syntax
open Monadic

let pp_learned fmt (b : unit Branch.t) =
  Fmt.pf fmt "learned = %a; learned types = %a"
    Fmt.(Dump.seq Expr.pp)
    (Expr.Set.to_seq (Branch.learned b))
    Fmt.(Dump.list (Dump.pair string (of_to_string Type.str)))
    (Branch.learned_types b)

let fresh_pc () =
  let gamma = Engine.Type_env.init () in
  (gamma, Pc.make ~pfs:(Engine.PFS.init ()) ~gamma ~matching:false ())

let x = Expr.LVar "#x"
let is_int e = Expr.Infix.(Expr.typeof e == Expr.type_ IntType)
let len2 e = Expr.Infix.(Expr.list_length e == Expr.int 2)

(* ------------------------------------------------------------------ *)
(* 1. A learned fact types a variable for every sibling branch         *)
(* ------------------------------------------------------------------ *)

(* Two sibling branches of one computation: the first learns that [#x] is a
   list of two elements, the second that [#x] is an integer. The two are
   separate paths, so each should keep its own fact. [Pc.extend] reduces a
   learned fact against the computation's base type environment, and the
   reducer's typing ([Typing.Type_lexpr.infer_type], through [type_lexpr])
   extends that environment in place: the first branch records [#x : List]
   in it, and the second branch's [typeof #x == Int] then reduces to
   [false].

   Believed a bug. [Pc] treats its type environment as shared and immutable
   (it copies it before adding a branch's learned types, [Pc.to_gpc],
   [FOSolver.materialize]), but [Pc.extend] hands the shared one to the
   reducer, whose typing extends it. In a symbolic run the shared environment
   is the state's own, so a fact learned on one path types the variable on
   every path the same step returns, and can make a satisfiable path read as
   infeasible. *)
let finding_1 () =
  let gamma, pc = fresh_pc () in
  let d =
    Delayed.branches
      [
        Delayed.return ~learned:[ len2 x ] ();
        Delayed.return ~learned:[ is_int x ] ();
      ]
  in
  let bs = Delayed.resolve ~curr_pc:pc d in
  Fmt.pr "@[<v 2>1. Learned facts leak a type into sibling branches.@,";
  Fmt.pr "base type environment before: (empty)@,";
  Fmt.pr "base type environment after:  %a@," Engine.Type_env.pp gamma;
  List.iteri (fun k b -> Fmt.pr "branch %d: %a@," (k + 1) pp_learned b) bs;
  Fmt.pr
    "expected: branch 2 learns #x : Int and is satisfiable; the base type \
     environment is unchanged@,";
  Fmt.pr "got: branch 2 %s@]@.@."
    (if
       List.exists
         (fun b -> Expr.Set.mem Expr.false_ (Branch.learned b))
         (List.tl bs)
     then "learned false (a satisfiable path became infeasible)"
     else "kept its fact")

(* ------------------------------------------------------------------ *)
(* 2. A learned disjunction over a variable's type keeps one side      *)
(* ------------------------------------------------------------------ *)

(* "[#x] is an integer, or a list of two" learned as one fact. The reducer
   types the whole formula, infers [#x : List] from the second disjunct, and
   then reduces the first to [false]: the fact learned is the second
   disjunct alone, which excludes every path where [#x] is an integer.

   Believed a bug: the reduction is not an equivalence, and dropping a
   satisfiable disjunct loses paths, which verification cannot afford. It
   comes from the same in-place inference as finding 1, applied within one
   formula: the typing gives a variable one type for the whole formula. If
   one type per variable per formula is intended, the reducer should refuse
   such a formula, not narrow it. *)
let finding_2 () =
  let gamma, pc = fresh_pc () in
  let fact =
    Expr.Infix.(is_int x || (Expr.typeof x == Expr.type_ ListType && len2 x))
  in
  let bs = Delayed.resolve ~curr_pc:pc (Delayed.return ~learned:[ fact ] ()) in
  Fmt.pr
    "@[<v 2>2. A learned disjunction over a variable's type keeps one side.@,";
  Fmt.pr "fact learned: %a@," Expr.pp fact;
  List.iter (fun b -> Fmt.pr "path: %a@," pp_learned b) bs;
  Fmt.pr "base type environment after: %a@," Engine.Type_env.pp gamma;
  (* is the integer case still possible on that path? *)
  let sat_int =
    List.map
      (fun b ->
        Delayed.resolve ~curr_pc:(Branch.pc b)
          (Delayed.check_sat Expr.Infix.(x == Expr.int 5)))
      bs
    |> List.concat_map (List.map Branch.value)
  in
  Fmt.pr "expected: #x == 5 is satisfiable on the path (the first disjunct)@,";
  Fmt.pr "got: #x == 5 satisfiable = %a@]@.@." Fmt.(Dump.list bool) sat_int

(* ------------------------------------------------------------------ *)
(* 3. With a list's length known, a type fact about its element is not *)
(*    entailed by itself                                               *)
(* ------------------------------------------------------------------ *)

(* The path knows [l-len #l == 2] and [typeof l-nth(#l, 0) == Int]. Asking
   whether it entails the second fact should answer yes, and whether the
   fact's negation is satisfiable, no. Without the length fact both answers
   are right; with it, the entailment fails while the negation is still
   unsatisfiable, so the two queries disagree on one path.

   Believed a bug: an incompleteness of [FOSolver.check_entailment] (which
   [Delayed.entails] and [match%ent] use) beside [FOSolver.sat]. It answers
   "not entailed", which is safe for soundness, but a [match%ent] that tests
   an element's type then misses the branch the path condition proves. Where
   the length is known and the list is untouched the entailment's own
   simplification likely rewrites the list into its elements on one side
   only; not traced further. *)
let finding_3 () =
  let l = Expr.LVar "#l" in
  let e = Expr.list_nth l 0 in
  let fact = is_int e in
  let lenf = Expr.Infix.(Expr.list_length l == Expr.int 2) in
  let run pc q = Delayed.resolve ~curr_pc:pc q |> List.map Branch.value in
  let pc_of facts =
    let gamma = Engine.Type_env.init () in
    Engine.Type_env.update gamma "#l" ListType;
    Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()
  in
  let report facts =
    let pc = pc_of facts in
    Fmt.pr "path %a: entails = %a, negation sat = %a, goal reduces to %a@,"
      Fmt.(Dump.list Expr.pp)
      facts
      Fmt.(Dump.list bool)
      (run pc (Delayed.entails [] fact))
      Fmt.(Dump.list bool)
      (run pc (Delayed.check_sat (Expr.Infix.not fact)))
      Expr.pp
      (Engine.Reduction.reduce_lexpr ~pfs:pc.Pc.pfs ~gamma:pc.Pc.gamma fact)
  in
  Fmt.pr
    "@[<v 2>3. With a list's length known, a type fact about its element is \
     not entailed by itself.@,";
  Fmt.pr "goal: %a@," Expr.pp fact;
  report [ fact ];
  report [ lenf; fact ];
  Fmt.pr
    "expected: entails = [true], negation sat = [false] on both paths@]@.@."

(* ------------------------------------------------------------------ *)
(* 4. The reducer treats [as_int] as exact on non-integral floats      *)
(* ------------------------------------------------------------------ *)

(* [as_int] truncates ([CExprEval]: [Z.of_float]; the solver: [real_to_int],
   which rounds down). Two rewrites in [Reduction] hold only for integral
   arguments:
   - [Reduction.ml:1420-1423] distributes it over [+.] and [*.]:
     [as_int (a +. b)] becomes [as_int a i+ as_int b];
   - [Reduction.ml:1838-1845] turns [as_int x == y] into [as_num y == x].
   Each part below bounds float variables strictly between integers (bounds,
   not equalities, so that no literal is substituted and folded) and asks
   whether a fact that holds for some values is satisfiable.

   Believed a bug: both make a satisfiable formula unsatisfiable. In a
   symbolic run that drops paths, and Gillian-C, which converts a float to an
   integer with [as_int], reports a counterexample to
   [(int)(x / 2.0) == x / 2] ([examples/integers/float_to_int.c]). *)
let finding_4 () =
  let a = Expr.LVar "#a" and b = Expr.LVar "#b" and f = Expr.LVar "#f" in
  let pc_of facts =
    let gamma = Engine.Type_env.init () in
    List.iter
      (fun v -> Engine.Type_env.update gamma v NumberType)
      [ "#a"; "#b"; "#f" ];
    Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()
  in
  let report facts goal witness =
    let pc = pc_of facts in
    Fmt.pr "path %a@," Fmt.(Dump.list Expr.pp) facts;
    Fmt.pr "goal %a reduces to %a@," Expr.pp goal Expr.pp
      (Engine.Reduction.reduce_lexpr ~pfs:pc.Pc.pfs ~gamma:pc.Pc.gamma goal);
    Fmt.pr "expected: satisfiable (%s)@," witness;
    Fmt.pr "got: satisfiable = %a@,"
      Fmt.(Dump.list bool)
      (Delayed.resolve ~curr_pc:pc (Delayed.check_sat goal)
      |> List.map Branch.value)
  in
  let open Expr.Infix in
  let between lo v hi = [ Expr.num lo <. v; v <. Expr.num hi ] in
  Fmt.pr
    "@[<v 2>4. The reducer treats as_int as exact on non-integral floats.@,";
  Fmt.pr "(a) as_int over a sum@,";
  report
    (between 0.4 a 0.6 @ between 0.4 b 0.6)
    (Expr.int 1 <= Expr.num_to_int (a +. b))
    "#a = #b = 0.55: as_int 1.1 = 1";
  Fmt.pr "(b) as_int in an equality@,";
  report (between 0.25 f 0.75)
    (Expr.num_to_int f == Expr.int 0)
    "#f = 0.5: as_int 0.5 = 0";
  Fmt.pr "@]@."

let () =
  finding_1 ();
  finding_2 ();
  finding_3 ();
  finding_4 ()
