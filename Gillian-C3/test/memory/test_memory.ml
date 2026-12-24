(* Checks of the memory as the verifier uses it ([C3gil_lib.MonadicSMemory], the
   CSE block-tree stack beside the global environment), run against Gillian's
   solver:
   - a location the path proves equal to a known one only through list
     equalities is resolved to it, for a map index and for a stored pointer's
     location, and a location the path leaves open is not;
   - a consume that finds its resource absent is a miss the matcher may recover
     from by unfolding, with no fix offered, and a consume over a resource of
     another kind, over an empty window, or on a freed block, is not;
   - the boundary's wrap leaves an offset as it is where the path admits no
     value outside [0, 2^64), a path false elsewhere included, and adds
     nothing to the path;
   - a move has five arguments: with a value for the block it is an error, even
     where one of five would succeed or miss.
   A check that fails prints FAIL and the program exits with 1. *)

open Gil_syntax
open Monadic
module M = C3gil_lib.MonadicSMemory
module SS = Gillian.Utils.Containers.SS

let failures = ref 0
let passes = ref 0

let check name b =
  if b then incr passes
  else (
    incr failures;
    Fmt.pr "FAIL %s@." name)

let i = Expr.int
let s = Expr.string
let lv x = Expr.LVar x
let tint k = Expr.EList [ s "int"; i k ]
let ( == ) = Expr.Infix.( == )

let pc_of ~types facts =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, t) -> Engine.Type_env.update gamma x t) types;
  Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()

let run ?(types = []) ?(facts = []) d =
  List.map Branch.value (Delayed.resolve ~curr_pc:(pc_of ~types facts) d)

let empty () = M.init Cse_memory.Global_env.empty
let fresh_loc () = Expr.ALoc (ALoc.alloc ())

let produce_exn ?types ?facts name st args =
  match run ?types ?facts (M.produce ~core_pred:name st args) with
  | [ st' ] -> st'
  | l -> Fmt.failwith "setup: produce %s gave %d branches" name (List.length l)

(* the locations the exported state names, as the map's indices *)
let indices st =
  List.filter_map
    (function
      | Asrt.CorePred (_, idx :: _, _) -> Some idx
      | _ -> None)
    (M.assertions st)
  |> List.sort_uniq Expr.compare

(* {1 Locations proved equal through list equalities} *)

let () =
  let a = fresh_loc () in
  let b = fresh_loc () in
  let st = produce_exn "mem_perm" (empty ()) [ a; i 3 ] in
  let st = produce_exn "mem_perm" st [ b; i 3 ] in
  (* A struct's fields [#x], destructured twice, as a predicate's body does: once
     with the pointer member as a fresh pair, once as a list whose last element
     is the allocator [#y], itself [a]. So [#l] is [a] only through both lists.
     The same for [#m] and [b] through [#z]. *)
  let types =
    [
      ("#x", Type.ListType);
      ("#y", Type.ListType);
      ("#al", Type.ListType);
      ("#l", Type.ObjectType);
      ("#o", Type.IntType);
      ("#z", Type.ListType);
      ("#w", Type.ListType);
      ("#bl", Type.ListType);
      ("#m", Type.ObjectType);
      ("#n", Type.IntType);
    ]
  in
  let long k = Expr.EList [ s "long"; k ] in
  let facts =
    [
      lv "#x" == Expr.EList [ long (lv "#c"); lv "#y" ];
      lv "#x" == Expr.EList [ long (lv "#d"); Expr.EList [ lv "#l"; lv "#o" ] ];
      lv "#al" == lv "#y";
      lv "#al" == Expr.EList [ a; i 0 ];
      lv "#z" == Expr.EList [ long (lv "#e"); lv "#w" ];
      lv "#z" == Expr.EList [ long (lv "#f"); Expr.EList [ lv "#m"; lv "#n" ] ];
      lv "#bl" == lv "#w";
      lv "#bl" == Expr.EList [ b; i 8 ];
    ]
  in
  (match
     run ~types ~facts
       (M.produce ~core_pred:"mem_single" st
          [ lv "#l"; i 0; s "int32"; tint 5 ])
   with
  | [ st' ] ->
      check "an index equal to a key through list equalities is that key"
        (indices st' = List.sort_uniq Expr.compare [ a; b ])
  | l ->
      check
        (Fmt.str "an index through list equalities: one branch, not %d"
           (List.length l))
        false);
  (match
     run ~types ~facts
       (M.produce ~core_pred:"mem_single" st
          [ a; i 0; s "ptr"; Expr.EList [ lv "#m"; lv "#n" ] ])
   with
  | [ st' ] ->
      let stored =
        List.exists
          (function
            | Asrt.CorePred ("mem_single", _, [ Expr.EList [ l; _ ] ]) ->
                Expr.equal l b
            | _ -> false)
          (M.assertions st')
      in
      check "a stored pointer's location equal to a key through lists is it"
        stored
  | l ->
      check
        (Fmt.str "a stored pointer through list equalities: one branch, not %d"
           (List.length l))
        false);
  (match
     run ~types ~facts
       (M.execute_action ~action_name:"mem_store" st
          [ s "int32"; lv "#l"; i 0; tint 7 ])
   with
  | [ Error e ] ->
      (* the block [a] holds the level and no cell: the store misses on [a],
         not on a block of its own *)
      check "a store through such an index misses on the key's block"
        (M.can_fix e && (M.get_recovery_tactic st e).try_unfold = Some [ a ])
  | l ->
      check
        (Fmt.str "a store through such an index: one error, not %d branches"
           (List.length l))
        false);
  (let st = produce_exn "mem_single" st [ a; i 0; s "int32"; tint 5 ] in
   match
     run ~types ~facts
       (M.consume ~core_pred:"mem_single" st [ lv "#l"; i 0; s "int32" ])
   with
   | [ Ok (st', [ v ]) ] ->
       check "a consume through such an index finds the key's cell"
         (Expr.equal v (tint 5) && indices st' = [ a; b ])
   | l ->
       check
         (Fmt.str "a consume through such an index: one success, not %d"
            (List.length l))
         false);
  (* nothing relates [#u] to a known location: the fallback takes a fresh one *)
  match
    run
      ~types:[ ("#u", Type.ObjectType) ]
      (M.produce ~core_pred:"mem_single" st [ lv "#u"; i 0; s "int32"; tint 5 ])
  with
  | [ st' ] ->
      check "an index the path leaves open is a location of its own"
        (List.length (indices st') = 3)
  | l ->
      check (Fmt.str "an open index: one branch, not %d" (List.length l)) false

(* {1 Consumes that find nothing, and consumes that find something else} *)

let () =
  let a = fresh_loc () in
  let missing = empty () in
  let perm_only = produce_exn "mem_perm" missing [ a; i 3 ] in
  let cells = produce_exn "mem_single" missing [ a; i 0; s "int32"; tint 5 ] in
  let full =
    let st = produce_exn "mem_perm" missing [ a; i 3 ] in
    let st = produce_exn "mem_bounds" st [ a; i 8 ] in
    let st = produce_exn "mem_single" st [ a; i 0; s "int32"; tint 5 ] in
    produce_exn "mem_hole" st [ a; i 4; i 8 ]
  in
  let freed = produce_exn "mem_freed" missing [ a ] in
  (* [full] with its value consumed: [\[0,4)] not owned, [\[4,8)] undefined *)
  let half =
    match
      run (M.consume ~core_pred:"mem_single" full [ a; i 0; s "int32" ])
    with
    | [ Ok (st, _) ] -> st
    | l -> Fmt.failwith "setup: consume gave %d branches" (List.length l)
  in
  let consume_err label name st ins =
    match run (M.consume ~core_pred:name st ins) with
    | [ Error e ] -> Some e
    | [ Ok _ ] ->
        check (label ^ ": an error, not a success") false;
        None
    | l ->
        check (Fmt.str "%s: one branch, not %d" label (List.length l)) false;
        None
  in
  let miss label name st ins =
    match consume_err label name st ins with
    | Some e ->
        check (label ^ ": fixable") (M.can_fix e);
        check (label ^ ": no fix offered") (M.get_fixes e = []);
        check
          (label ^ ": recovery unfolds at the location")
          ((M.get_recovery_tactic st e).try_unfold = Some [ a ])
    | None -> ()
  in
  let not_fixable label name st ins =
    match consume_err label name st ins with
    | Some e -> check (label ^ ": not fixable") (not (M.can_fix e))
    | None -> ()
  in
  let single = [ a; i 0; s "int32" ] in
  let array = [ a; i 0; i 2; s "int32" ] in
  (* a missing block *)
  miss "single, missing block" "mem_single" missing single;
  miss "array, missing block" "mem_array" missing array;
  miss "hole, missing block" "mem_hole" missing [ a; i 4; i 8 ];
  miss "zeros, missing block" "mem_zeros" missing [ a; i 0; i 4 ];
  miss "bounds, missing block" "mem_bounds" missing [ a ];
  miss "perm, missing block" "mem_perm" missing [ a ];
  miss "freed, missing block" "mem_freed" missing [ a ];
  (* a window not owned *)
  miss "single, no tree" "mem_single" perm_only single;
  miss "array, no tree" "mem_array" perm_only array;
  miss "hole, no tree" "mem_hole" perm_only [ a; i 4; i 8 ];
  miss "zeros, no tree" "mem_zeros" perm_only [ a; i 0; i 4 ];
  miss "bounds, not held" "mem_bounds" perm_only [ a ];
  miss "array, reaching past the tree" "mem_array" cells array;
  miss "hole, outside the tree" "mem_hole" cells [ a; i 4; i 8 ];
  (* past the bound too: Gillian-C's consumers answer [BufferOverrun] there,
     which is not fixable; no unfold can find it, so a miss only costs a try *)
  miss "single, outside the tree" "mem_single" full [ a; i 8; s "int32" ];
  miss "single, a window not owned" "mem_single" half single;
  miss "hole, a window partly owned" "mem_hole" half [ a; i 0; i 8 ];
  (* a permission not held *)
  miss "perm, not held" "mem_perm" cells [ a ];
  (* a resource of another kind *)
  not_fixable "zeros over a value" "mem_zeros" cells [ a; i 0; i 4 ];
  (* undefined bytes are read as undefined values, not refused *)
  let read label name st ins =
    match run (M.consume ~core_pred:name st ins) with
    | [ Ok (_, outs) ] -> Some outs
    | l ->
        check
          (Fmt.str "%s: one success, not %d branches" label (List.length l))
          false;
        None
  in
  (match
     read "array over a value and undefined bytes" "mem_array" full array
   with
  | Some [ xs ] ->
      check
        "array over a value and undefined bytes: its second element is \
         undefined"
        (Expr.equal
           (Engine.Reduction.reduce_lexpr (Expr.list_nth xs 1))
           (Expr.Lit Undefined))
  | Some _ | None ->
      check "array over a value and undefined bytes: one list" false);
  check "single over undefined bytes: undefined"
    (read "single over undefined bytes" "mem_single" full [ a; i 4; s "int32" ]
    = Some [ Expr.Lit Undefined ]);
  not_fixable "hole across a value" "mem_hole" full [ a; i 2; i 6 ];
  not_fixable "freed on a live block" "mem_freed" cells [ a ];
  (* an empty window: the resource is false, so it is never held *)
  not_fixable "hole, an empty window" "mem_hole" full [ a; i 4; i 4 ];
  not_fixable "hole, an empty window, no tree" "mem_hole" perm_only
    [ a; i 4; i 4 ];
  not_fixable "hole, an empty window, missing block" "mem_hole" missing
    [ a; i 4; i 4 ];
  (* a freed block *)
  not_fixable "single on a freed block" "mem_single" freed single;
  not_fixable "array on a freed block" "mem_array" freed array;
  not_fixable "hole on a freed block" "mem_hole" freed [ a; i 4; i 8 ];
  not_fixable "zeros on a freed block" "mem_zeros" freed [ a; i 0; i 4 ];
  not_fixable "perm on a freed block" "mem_perm" freed [ a ];
  not_fixable "bounds on a freed block" "mem_bounds" freed [ a ]

(* {1 The arguments of a move}

   This memory's block takes no value from a move's caller
   ([Sigs.STACK_BLOCK.mark_subtree]). *)

let () =
  let a = fresh_loc () and b = fresh_loc () in
  let st = produce_exn "mem_perm" (empty ()) [ a; i 3 ] in
  let move st args = run (M.execute_action ~action_name:"mem_move" st args) in
  let five size = [ a; i 0; b; i 0; i size ] in
  check "a move of no bytes succeeds"
    (match move st (five 0) with
    | [ Ok (_, []) ] -> true
    | _ -> false);
  check "a move from a block that is not there misses"
    (match move st (five 4) with
    | [ Error e ] -> M.can_fix e
    | _ -> false);
  (* the printer breaks lines where it likes *)
  let words = Str.(global_replace (regexp "[ \n]+") " ") in
  let contains text part =
    match Str.(search_forward (regexp_string part) text 0) with
    | _ -> true
    | exception Not_found -> false
  in
  let ill_shaped label args =
    match move st args with
    | [ Error e ] ->
        let named =
          Fmt.str "Move_args [%a]" Fmt.(list ~sep:semi Expr.pp) args
        in
        check
          (label ^ ": the error names the arguments")
          (contains (words (Fmt.to_to_string M.pp_err_t e)) (words named));
        check (label ^ ": not fixable") (not (M.can_fix e))
    | l ->
        check
          (Fmt.str "%s: one error, not %d branches" label (List.length l))
          false
  in
  List.iter
    (fun value ->
      let given = Fmt.str "a move of %d bytes with %a" in
      ill_shaped (given 0 Expr.pp value) (five 0 @ [ value ]);
      ill_shaped (given 4 Expr.pp value) (five 4 @ [ value ]))
    [ s "value"; i 1; Expr.true_ ];
  ill_shaped "a move of four arguments" [ a; i 0; b; i 0 ];
  ill_shaped "a move of seven arguments" (five 0 @ [ s "value"; s "value" ])

(* {1 The boundary's wrap of an offset}

   [CseMemory.wrap] gives the offset itself where the path admits no value
   outside [0, 2^64), and its value modulo 2^64 otherwise; it adds nothing to
   the path. The solver consults the facts connected to the offset, so a path
   made false by facts about other variables answers from the offset's own
   bounds: the case of a branch an unfold produces and its final check
   drops. *)

module Cm = Cse_memory.Cse_states.CseMemory

let () =
  let x = lv "#x" in
  let e = Expr.Infix.(x + i 8) in
  let wrapped =
    Expr.Infix.(
      Expr.imod (Expr.imod e Cm.modulus_e + Cm.modulus_e) Cm.modulus_e)
  in
  let types = [ ("#x", Type.IntType); ("#a", Type.ListType) ] in
  let wrap label ~facts expected =
    match Delayed.resolve ~curr_pc:(pc_of ~types facts) (Cm.wrap e) with
    | [ b ] ->
        check
          (label ^ ": the expected offset")
          (Expr.equal (Branch.value b) expected);
        check
          (label ^ ": nothing added to the path")
          (Expr.Set.is_empty (Branch.pc b).Pc.learned)
    | l -> check (Fmt.str "%s: one branch, not %d" label (List.length l)) false
  in
  let bounded = Expr.Infix.[ i 0 <= x; x + i 32 < Cm.modulus_e ] in
  (* an allocator equated with NULL and with a pointer, as in a case an unfold
     of a byte buffer produces against the path *)
  let elsewhere =
    [
      lv "#a" == Expr.EList [ s "long"; i 0 ];
      lv "#a" == Expr.EList [ fresh_loc (); i 0 ];
    ]
  in
  wrap "a path that does not bound the offset" ~facts:[] wrapped;
  wrap "a path that bounds the offset" ~facts:bounded e;
  wrap "a contradictory path that bounds the offset"
    ~facts:(bounded @ elsewhere) e;
  wrap "a path whose facts on the offset contradict each other"
    ~facts:Expr.Infix.[ x < i 0; i 0 <= x ]
    e;
  wrap "a path contradictory elsewhere that does not bound the offset"
    ~facts:elsewhere wrapped

let () =
  Fmt.pr "%d checks, %d failures@." (!passes + !failures) !failures;
  if !failures > 0 then exit 1
