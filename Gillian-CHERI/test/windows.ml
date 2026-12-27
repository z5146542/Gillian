(* The four moves of the symbolic half, on windows with unknowns. The first two
   parts have the symbolic examples of the Rocq (bot_theories/Stacks/Cheri/
   CheriMoveEntryChecks.v and CheriRefusalsChecks.v) under their names; what the
   Rocq says of the relation between the halves is a question to each path's
   condition here. The last has what follows from them for a block.

   Left out: [cleared_anywhere], on what a move publishes in the
   under-approximating modes, which this instance does not run. The examples of
   the concrete half are in moves.ml. *)

open Gil_syntax
open Monadic
open Both
open Symb.CheriTree
module N = Symb.CheriNode
module Entry = Symb.CheriMoveEntry
module Moves = Symb.CheriMove
module Refusals = Symb.CheriRefusals
module CV = Symb.CapValue
module Block = Symb.CheriMemory.Block

let i = Expr.int
let lv x = Expr.LVar x
let cap16 = Cheri_gil_lib.CheriConfig.cap_chunk
let u8 = Chunk.Mint8unsigned

(* {1 Windows} *)

let owned n lo hi = leaf (Owned n) (lo, hi)
let one c : N.t = Single { chunk = cap16; value = Scap c }

(* bytes [from, from + len) of a capability, or of what may be one *)
let part c from len : N.t =
  N.slice (N.arr_node ~ranged:false cap16 (EList [ c ]) Expr.one_i) ~from ~len

(* the elements of a list, as many as it has *)
let many ?(ranged = false) chunk l : N.t =
  Array { chunk; values = l; ranged; defined = false }

let x = lv "#x"
let y = lv "#y"
let l = lv "#l"

let types =
  Type.
    [
      ("#x", ListType);
      ("#y", ListType);
      ("#l", ListType);
      ("#a", IntType);
      ("#d", IntType);
      ("#n", IntType);
      ("#k", IntType);
    ]

(* [d]'s paths from [facts] *)
let run ?(facts = []) d =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, ty) -> Engine.Type_env.update gamma x ty) types;
  let pc = Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false () in
  List.map
    (fun b -> (Branch.value b, Branch.pc b))
    (Delayed.resolve ~curr_pc:pc d)

(* No state of the path is without [fact]. *)
let holds pc fact = not (FOSolver.sat ~pc:(Pc.copy pc) (Expr.Infix.not fact))

(* The tree as it prints, its expressions reduced: a branch's node is its
   children's merge, whatever expressions it is written with. *)
let shown (w : tree) =
  let rec leaves (w : tree) =
    match w.children with
    | Some (l, r) -> leaves l @ leaves r
    | None -> [ w ]
  in
  let reduce = Engine.Reduction.reduce_lexpr in
  let node = function
    | Owned n -> Fmt.str "%a" N.pp (N.substitution ~le_subst:reduce n)
    | NotOwned _ -> "not owned"
  in
  List.map
    (fun (w : tree) ->
      let lo, hi = w.span in
      Fmt.str "[%a, %a) %s" Expr.pp (reduce lo) Expr.pp (reduce hi)
        (node w.node))
    (leaves w)

let same w w' = List.equal String.equal (shown w) (shown w')

(* Each branch holds the merge of its children. *)
let rec merged ?facts (w : tree) =
  match w.children with
  | None -> true
  | Some (left, right) ->
      let at_top (w : tree) = shown { w with children = None } in
      List.exists
        (fun (w', _) -> at_top w = at_top w')
        (run ?facts (branch_no_fold ~left ~right))
      && merged ?facts left && merged ?facts right

(* Each path of [d] stores the window of one of [cases], under that case's
   facts; and each case has a path. *)
let stores ?facts name d cases =
  let bs = run ?facts d in
  let case_of = function
    | Error _ -> None
    | Ok w -> List.find_opt (fun (w', _) -> same w w') cases
  in
  check
    (Fmt.str "%s: %d paths" name (List.length bs))
    (bs <> []
    && List.for_all
         (fun (r, pc) ->
           match case_of r with
           | Some (_, facts) -> List.for_all (holds pc) facts
           | None ->
               (match r with
               | Ok w ->
                   Fmt.pr "     %a@." Fmt.(list ~sep:comma string) (shown w)
               | Error e -> Fmt.pr "     %s@." e);
               false)
         bs);
  check (name ^ ", its branches")
    (List.for_all
       (fun (r, _) -> Result.fold ~ok:(merged ?facts) ~error:(fun _ -> true) r)
       bs);
  List.iter
    (fun case ->
      check (name ^ ", each window")
        (List.exists
           (fun (r, _) -> Option.equal ( == ) (case_of r) (Some case))
           bs))
    cases

let stops ?facts name d =
  check name (List.for_all (fun (r, _) -> Result.is_error r) (run ?facts d))

(* {1 CheriMoveEntryChecks.v} *)

(* a capability at 16, and the first half of another at 32 *)
let two_leaves a b =
  match run (branch_no_fold ~left:a ~right:b) with
  | [ (w, _) ] -> w
  | _ -> assert false

let window c c' =
  two_leaves (owned (one c) (i 16) (i 32)) (owned (part c' 0 8) (i 32) (i 40))

let caps = [ CV.is_cap x; CV.is_cap y ]

(* What tells a capability from an integer and undefined, in one question *)
let a_list e = Expr.type_eq e Type.ListType

let () =
  let clear keep lo w = Entry.clear ~keep ~lo w in
  let off = CV.untag in
  stores "edge_cleared" ~facts:caps
    (clear true (i 48) (window x y))
    [ (window x (off y), []) ];
  stores "moved_cleared" ~facts:caps
    (clear true (i 44) (window x y))
    [ (window (off x) (off y), []) ];
  List.iter
    (fun lo ->
      stores "dropped_cleared" ~facts:caps
        (clear false (i lo) (window x y))
        [ (window (off x) (off y), []) ])
    [ 48; 44 ];
  (* The end of an array of unknown length is a place, *)
  let array hi = owned (many cap16 l) (i 16) hi in
  let n = lv "#n" and k = lv "#k" in
  let whole = Expr.Infix.[ i 0 < k; n == i 16 + (i 16 * k) ] in
  stores "array_kept" ~facts:whole
    (clear true (i 48) (array n))
    [ (array n, []) ];
  (* and elsewhere its tags cannot be cleared. *)
  stops "array_unknown" ~facts:whole (Entry.untag_tree (array n));
  stops "array_unknown, moved" ~facts:whole (clear true (i 44) (array n));
  (* Of an array's end only the element that is cut is read. *)
  let e = Expr.list_nth l 1 in
  let cut e = owned (part e 8 8) (i 24) (i 32) in
  stores "array_end"
    ~facts:Expr.Infix.[ Expr.list_length l == k; i 2 <= k ]
    (Entry.untag_tree (cut e))
    [ (cut (off e), [ a_list e ]); (cut e, [ Expr.Infix.not (a_list e) ]) ];
  List.iter
    (fun ch ->
      let w = owned (many ~ranged:true ch l) (i 0) n in
      stores "integers_kept" (clear true (lv "#d") w) [ (w, []) ];
      stores "integers_kept, without tags" (clear false (lv "#d") w) [ (w, []) ])
    [ Chunk.Mint32; u8 ]

(* A window's start, and both its ends in one capability *)
let () =
  let off = CV.untag in
  let b = owned (part x 8 8) (i 24) (i 32) in
  stores "a start that cuts a capability" ~facts:caps
    (Entry.clear ~keep:true ~lo:(i 40)
       (two_leaves b (owned (one y) (i 32) (i 48))))
    [
      ( two_leaves
          (owned (part (off x) 8 8) (i 24) (i 32))
          (owned (one y) (i 32) (i 48)),
        [] );
    ];
  stores "inside one capability" ~facts:caps
    (Entry.clear ~keep:true ~lo:(i 36) (owned (part x 4 8) (i 20) (i 28)))
    [ (owned (part (off x) 4 8) (i 20) (i 28), []) ];
  let three a b c = two_leaves a (two_leaves b c) in
  stores "both ends cut a capability" ~facts:caps
    (Entry.clear ~keep:true ~lo:(i 40)
       (three
          (owned (part x 8 8) (i 24) (i 32))
          (owned (one y) (i 32) (i 48))
          (owned (part x 0 8) (i 48) (i 56))))
    [
      ( three
          (owned (part (off x) 8 8) (i 24) (i 32))
          (owned (one y) (i 32) (i 48))
          (owned (part (off x) 0 8) (i 48) (i 56)),
        [] );
    ];
  (* A place in two leaves is read off the node of the branch over them. *)
  let halves =
    two_leaves
      (owned (part x 0 8) (i 32) (i 40))
      (owned (part x 8 8) (i 40) (i 48))
  in
  let tag_of w =
    let open Symb.CheriActions.DR.Syntax in
    let** w = w in
    Refusals.place_says CV.tag w (i 32)
  in
  let reads name w fact =
    let bs = run ~facts:caps (tag_of w) in
    check name
      (bs <> []
      && List.for_all
           (function
             | Ok e, pc -> holds pc Expr.Infix.(e == fact)
             | Error _, _ -> false)
           bs)
  in
  reads "a place in two leaves" (Delayed_result.ok halves) (CV.tag x);
  reads "a place in two leaves, cleared" (Entry.untag_tree halves) Expr.false_;
  (* the two ends inside one array of two *)
  let two c c' = many cap16 (EList [ c; c' ]) in
  stores "an array of two" ~facts:caps
    (Entry.untag_tree (owned (two x y) (i 0) (i 32)))
    [ (owned (two (off x) (off y)) (i 0) (i 32), []) ];
  (* two runs of zeros under one branch stay two leaves *)
  let zeros lo hi = owned N.Zeros (i lo) (i hi) in
  let runs c = two_leaves (two_leaves (zeros 0 8) (zeros 8 16)) c in
  stores "two runs beside a capability" ~facts:caps
    (Entry.untag_tree (runs (owned (one x) (i 16) (i 32))))
    [ (runs (owned (one (off x)) (i 16) (i 32)), []) ];
  (* its bytes, each a fragment *)
  let bytes c = many u8 (EList (List.init 16 (fun k -> CV.fragment (i k) c))) in
  stores "sixteen fragments" ~facts:caps
    (Entry.untag_tree (owned (bytes x) (i 0) (i 16)))
    [ (owned (bytes (off x)) (i 0) (i 16), []) ];
  (* a leaf whose node is a merge, with a capability in either part *)
  let ints = many ~ranged:true u8 l in
  let half c = part c 0 8 in
  let both left right : N.t = Merged { left; lwidth = i 8; right } in
  List.iter
    (fun (name, w) ->
      stores name ~facts:caps
        (Entry.untag_tree (owned (w x) (i 0) (i 16)))
        [ (owned (w (off x)) (i 0) (i 16), []) ])
    [
      ("a merge, its right part", fun c -> both ints (half c));
      ("a merge, its left part", fun c -> both (half c) ints);
    ];
  (* An unknown number of one integer is plain by its element. *)
  let same =
    owned (many u8 (BinOp (i 0, LstRepeat, lv "#n"))) (i 0) (lv "#n")
  in
  stores "one integer, many times" (Entry.untag_tree same) [ (same, []) ];
  stores "the end of a longer window" ~facts:caps
    (Entry.clear ~keep:true ~lo:(i 64)
       (two_leaves
          (owned (two x y) (i 0) (i 32))
          (owned (part x 0 4) (i 32) (i 36))))
    [
      ( two_leaves
          (owned (two x y) (i 0) (i 32))
          (owned (part (off x) 0 4) (i 32) (i 36)),
        [] );
    ];
  (* an element that may be a capability, undefined or an integer *)
  let e = Expr.list_nth l 0 in
  let w e = owned (many cap16 (EList [ e ])) (i 0) (i 16) in
  stores "an element of any kind"
    ~facts:Expr.Infix.[ Expr.list_length l == i 1 ]
    (Entry.untag_tree (owned (many cap16 l) (i 0) (i 16)))
    [ (w (off e), [ a_list e ]); (w e, [ Expr.Infix.not (a_list e) ]) ];
  (* a destination and a source at unknown offsets *)
  let a = lv "#a" and d = lv "#d" in
  let place e = Expr.Infix.(Entry.rest e == i 0) in
  let w c = owned (one c) a Expr.Infix.(a + i 16) in
  let kept = Expr.Infix.[ Entry.rest d == i 0; Entry.rest a == i 0 ] in
  let bs = run ~facts:caps (Entry.clear ~keep:true ~lo:d (w x)) in
  let tagged (w : tree) =
    match w.node with
    | Owned (Single { value = Scap c; _ }) -> Expr.equal c x
    | _ -> false
  in
  check "unknown offsets: a tag is kept from a place to a place"
    (List.exists
       (function
         | Ok w, _ -> tagged w
         | _ -> false)
       bs
    && List.for_all
         (function
           | Ok w, pc when tagged w -> List.for_all (holds pc) kept
           | Ok _, pc -> holds pc Expr.Infix.(not (place d && place a))
           | Error _, _ -> false)
         bs)

(* {1 The refusing moves} *)

(* A place with a byte overwritten holds no capability, so a move onto a
   capability without cap_store passes; and no byte keeps its tag, since a store
   of the byte that is missing would make the place whole. *)
let () =
  let broken c =
    two_leaves
      (owned (part c 0 15) (i 32) (i 47))
      (owned (many u8 (EList [ i 7 ])) (i 47) (i 48))
  in
  stores "refuse, a broken place" ~facts:caps
    (Delayed_result.map_error
       (Moves.stored Refuse ~lo:(i 64) (broken x))
       (Fmt.str "%a" Moves.pp_stop))
    [ (broken (CV.untag x), []) ];
  stores "refuse_local, a broken place" ~facts:caps
    (Delayed_result.map_error
       (Moves.stored Refuse_local ~lo:(i 64) (broken x))
       (Fmt.str "%a" Moves.pp_stop))
    [ (broken x, []) ]

(* {1 CheriRefusalsChecks.v} *)

(* The answers to a refusing move onto [lo], each with its path *)
let asked ?facts ?(ask = Refusals.asks_tag) lo w =
  run ?facts (Refusals.window_says ask ~lo w)

(* yes exactly under [fact] *)
let says ?facts ?ask name lo w fact =
  let bs = asked ?facts ?ask lo w in
  let answers b = List.filter (fun (r, _) -> r = Ok b) bs in
  let not_ e = Expr.Infix.not e in
  check (name ^ ", answered") (List.for_all (fun (r, _) -> Result.is_ok r) bs);
  check (name ^ ", yes")
    (answers true <> []
    && List.for_all (fun (_, pc) -> holds pc fact) (answers true));
  check (name ^ ", no")
    (answers false <> []
    && List.for_all (fun (_, pc) -> holds pc (not_ fact)) (answers false))

let never ?facts ?ask name lo w =
  let bs = asked ?facts ?ask lo w in
  check name (bs <> [] && List.for_all (fun (r, _) -> r = Ok false) bs)

let () =
  let at_32 n = owned n (i 32) (i 48) in
  says "tagged_refused, untagged_passes" ~facts:caps (i 64)
    (at_32 (one x))
    (CV.tag x);
  says "not global" ~facts:caps ~ask:Refusals.asks_local (i 64)
    (at_32 (one x))
    (CV.tagged_local x);
  (* the same window, cut in two and in three, and as bytes *)
  let cut k =
    two_leaves
      (owned (part x 0 k) (i 32) (i Stdlib.(32 + k)))
      (owned (part x k Stdlib.(16 - k)) (i Stdlib.(32 + k)) (i 48))
  in
  List.iter
    (fun k ->
      says (Fmt.str "cut in two, at %d" k) ~facts:caps (i 64) (cut k) (CV.tag x))
    [ 1; 5; 15 ];
  says "cut in three" ~facts:caps (i 64)
    (two_leaves
       (two_leaves
          (owned (part x 0 4) (i 32) (i 36))
          (owned (part x 4 4) (i 36) (i 40)))
       (owned (part x 8 8) (i 40) (i 48)))
    (CV.tag x);
  let bytes = List.init 16 (fun k -> CV.fragment (i k) x) in
  says "as sixteen fragments" ~facts:caps (i 64)
    (at_32 (many u8 (EList bytes)))
    (CV.tag x);
  never "with one fragment twice" ~facts:caps (i 64)
    (at_32 (many u8 (EList (CV.fragment (i 1) x :: List.tl bytes))));
  never "with a byte of another"
    ~facts:(caps @ Expr.Infix.[ not (x == y) ])
    (i 64)
    (two_leaves
       (owned (part x 0 15) (i 32) (i 47))
       (owned (part y 15 1) (i 47) (i 48)));
  never "ends that differ" ~facts:caps (i 52) (at_32 (one x));
  never "less than a place, at an unknown offset" ~facts:caps (lv "#d")
    (owned (part x 4 8) (lv "#a") Expr.Infix.(lv "#a" + i 8));
  (* two places: refused for either *)
  says "two capabilities" ~facts:caps (i 64)
    (two_leaves (at_32 (one x)) (owned (one y) (i 48) (i 64)))
    Expr.Infix.(CV.tag x || CV.tag y);
  (* ends that are not known *)
  let a = lv "#a" and d = lv "#d" in
  let w = owned (one x) a Expr.Infix.(a + i 16) in
  says "unknown_offsets, unknown_offsets_apart" ~facts:caps d w
    Expr.Infix.(CV.tag x && Entry.rest a == i 0 && Entry.rest d == Entry.rest a);
  (* The second place of a window whose first is cut *)
  let long =
    two_leaves
      (owned (many ~ranged:true u8 l) a Expr.Infix.(a + i 8))
      (owned (one x) Expr.Infix.(a + i 8) Expr.Infix.(a + i 24))
  in
  says "unknown_offsets, a longer window" ~facts:caps d long
    Expr.Infix.(CV.tag x && Entry.rest a == i 8 && Entry.rest d == i 8);
  (* {2 Windows of unknown length} *)
  let n = lv "#n" in
  let wide ch = Expr.Infix.(a + (i (Chunk.size ch) * n)) in
  let window ?ranged ch = owned (many ?ranged ch l) a (wide ch) in
  let plain w = Symb.CheriPlain.window_plain w in
  List.iter
    (fun ch ->
      let w = window ~ranged:true ch in
      let bs = asked d w in
      check "integers_pass, plain_bytes_pass"
        (match bs with
        | [ (Ok false, pc) ] -> Expr.Set.is_empty pc.Pc.learned
        | _ -> false))
    [ Chunk.Mint32; u8 ];
  check "not_plain" (not (plain (window cap16) || plain (window u8)));
  let bs = asked ~facts:Expr.Infix.[ i 0 < n ] d (window cap16) in
  let equal = Expr.Infix.(Entry.rest d == Entry.rest a) in
  check "unknown_length"
    (List.length bs = 2
    && List.for_all
         (function
           | Ok b, pc -> (not b) && holds pc (Expr.Infix.not equal)
           | Error _, pc -> holds pc equal)
         bs)

(* {1 The entry over a block} *)

let () =
  let produce blk (name, args) =
    let p = Option.get (Block.pred_from_str name) in
    match run ~facts:caps (Block.produce p blk args) with
    | [ (blk, _) ] -> blk
    | bs -> Fmt.failwith "setup: %s has %d paths" name (List.length bs)
  in
  let holding c =
    List.fold_left produce (Block.empty ())
      [
        ("bounds", [ i 32 ]);
        ("single", [ i 0; Expr.string "cap16"; c ]);
        ("hole", [ i 16; i 32 ]);
      ]
  in
  let n = lv "#n" in
  let unknown =
    produce (Block.empty ()) ("array", [ i 0; n; Expr.string "cap16"; l ])
  in
  let concrete tag =
    Symb.CapValue.update
      (cap_expr
         (fun _ -> Expr.Lit (Loc "$l1"))
         (Conc.CheriAuthorise.new_cap "1" Z.zero (Z.of_int 32)))
      (function
        | Tag -> Some (Expr.bool tag)
        | _ -> None)
  in
  let absent = Block.empty () in
  let move_from src hi tags dst =
    let open Symb.CheriActions.DR.Syntax in
    let mark = Option.get (Block.mark_subtree (Expr.string tags)) in
    let** w = Block.load_subtree src ~lo:(i 0) ~hi in
    Block.store_subtree dst ~lo:(i 0) (mark w)
  in
  let move c = move_from (holding c) (i 16) in
  let ends name d ok =
    match run d with
    | [ (r, _) ] -> check name (ok r)
    | bs -> check (Fmt.str "%s: one path, not %d" name (List.length bs)) false
  in
  let refused = function
    | Error e ->
        mentions (Block.show_err_t e) "PermitStoreCapViolation"
        && Block.classify e = Cse_states.Sigs.Error
    | Ok _ -> false
  in
  (* no answer of the model, and no fault of the program's *)
  let not_covered = function
    | Error e -> Block.classify e = Cse_states.Sigs.Abort
    | Ok _ -> false
  in
  let missed = function
    | Error e -> Block.classify e = Cse_states.Sigs.Miss
    | Ok _ -> false
  in
  ends "refused_before_miss" (move (concrete true) "refuse" absent) refused;
  ends "miss_below" (move (concrete true) "keep" absent) missed;
  ends "untagged_misses" (move (concrete false) "refuse" absent) missed;
  let long = Expr.Infix.(i 16 * n) in
  check "unknown_length, over a block"
    (let bs =
       run ~facts:Expr.Infix.[ i 0 < n ] (move_from unknown long "clear" absent)
     in
     bs <> [] && List.for_all (fun (r, _) -> not_covered r) bs);
  check "no kind of a move"
    (List.for_all
       (fun v -> Option.is_none (Block.mark_subtree v))
       [ Expr.string "Keep"; Expr.string ""; i 0; lv "#x" ])

let () = finish "windows"
