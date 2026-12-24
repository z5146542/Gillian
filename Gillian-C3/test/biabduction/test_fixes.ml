(* Checks of bi-abduction's fixes on the memory ([C3gil_lib.MonadicSMemory], the
   CSE block-tree stack beside the global environment), run against Gillian's
   solver.
   - Each miss gets exactly the fixes CSE states for the same miss
     ([BiAbductionChecks.v], the [Example] named at each check), as the port
     writes them: a block is its location, a position its offset, the
     permission [mem_perm], the bound [mem_bounds], undefined bytes [mem_hole],
     a byte array [mem_array] at "int8unsigned", a value as Gillian-C writes
     one, and every fresh variable typed. A level and a bound are integers. A
     fresh integer in a cell is in its chunk's range, stated as the fact
     [lo <= x && x < hi], CSE's [sin_range x ch] ([(lo - 1) < x && x < hi]).
     CSE states no type beside the range, which implies it; a Gillian fix
     types each fresh variable apart, so the port keeps [types(x : Int)].
   - A fix of a miss at a location the path does not resolve states which
     location it is, as CSE's [k(base e) = k(e)] does.
   - The action retried after a fix does not miss the same way. The engine
     retries an action after its fix with no bound ([BiState.execute_action]),
     so a fix that does not change the miss repeats for ever. The checks retry
     from the state the action ran in; the engine retries from the state of the
     branch that missed, which holds more facts, so it misses only where these
     checks would.
   - In bi-abduction an abort vanishes and an error does not; in verification
     an abort is a failure.
   - A failure prints and recovers as the map's or the move's own error.
   - Bi-abduction of a program with no global variable runs on the stack
     without levels: its misses are the full stack's with the permission left
     out, and a step that needs a level is refused, naming [--full-stack]: an
     action or a consume aborts, and a produce raises.
   A check that fails prints FAIL and the program exits with 1. *)

open Gil_syntax
open Monadic
module M = C3gil_lib.MonadicSMemory

let failures = ref 0
let passes = ref 0

let check name b =
  if b then incr passes
  else (
    incr failures;
    Fmt.pr "FAIL %s@." name)

let check_eq name ~expected actual =
  if String.equal expected actual then incr passes
  else (
    incr failures;
    Fmt.pr "FAIL %s@.  expected: %s@.  actual:   %s@." name expected actual)

let i = Expr.int
let s = Expr.string
let lv x = Expr.LVar x
let fresh_loc () = Expr.ALoc (ALoc.alloc ())
let tint k = Expr.EList [ s "int"; i k ]

(* {1 Paths, states and runs} *)

(* A path: its facts and the types of the variables it names. *)
type path = { facts : Expr.t list; types : (string * Type.t) list }

let path ?(types = []) facts = { facts; types }

let pc_of { facts; types } =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, t) -> Engine.Type_env.update gamma x t) types;
  Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()

(* The branches of [d] on the path [p], each with the path it continues on. *)
let run p d =
  List.map
    (fun b ->
      ( Branch.value b,
        {
          facts = p.facts @ Expr.Set.elements (Branch.learned b);
          types = p.types @ Branch.learned_types b;
        } ))
    (Delayed.resolve ~curr_pc:(pc_of p) d)

let produce (st, p) name args =
  match run p (M.produce ~core_pred:name st args) with
  | [ b ] -> b
  | l -> Fmt.failwith "setup: produce %s gave %d branches" name (List.length l)

(* A state built by producing each resource in turn on the path [p]. *)
let state ?(p = path []) resources =
  List.fold_left
    (fun sp (name, args) -> produce sp name args)
    (M.init Cse_memory.Global_env.empty, p)
    resources

let in_mode mode f =
  let saved = !Gillian.Utils.Config.current_exec_mode in
  Gillian.Utils.Config.current_exec_mode := mode;
  Fun.protect
    ~finally:(fun () -> Gillian.Utils.Config.current_exec_mode := saved)
    f

(* {1 Printing a fix} *)

let flat str =
  let b = Buffer.create (String.length str) in
  String.iter
    (fun c ->
      let c = if c = '\n' then ' ' else c in
      if
        c = ' '
        && Buffer.length b > 0
        && Buffer.nth b (Buffer.length b - 1) = ' '
      then ()
      else Buffer.add_char b c)
    str;
  String.trim (Buffer.contents b)

(* [str] with each name of [known] replaced by its label, and the variables and
   locations a fix takes fresh numbered in order of appearance: [#v1], [#v2],
   ..., and [#L1], ... *)
let rename ~known str =
  let n = String.length str in
  let fresh = Hashtbl.create 8 in
  let vars = ref 0 and locs = ref 0 in
  let b = Buffer.create n in
  let is_name_char c =
    (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || c = '_'
  in
  let rec go k =
    if k >= n then ()
    else if str.[k] = '#' then (
      let j = ref (k + 1) in
      while !j < n && is_name_char str.[!j] do
        incr j
      done;
      let tok = String.sub str k (!j - k) in
      let label =
        match List.assoc_opt tok known with
        | Some l -> l
        | None -> (
            let numbered prefix counter =
              incr counter;
              Fmt.str "%s%d" prefix !counter
            in
            match Hashtbl.find_opt fresh tok with
            | Some l -> l
            | None ->
                let l =
                  if String.starts_with ~prefix:"#lvar_" tok then
                    numbered "#v" vars
                  else if String.starts_with ~prefix:"#loc_" tok then
                    numbered "#L" locs
                  else tok
                in
                Hashtbl.add fresh tok l;
                l)
      in
      Buffer.add_string b label;
      go !j)
    else (
      Buffer.add_char b str.[k];
      go (k + 1))
  in
  go 0;
  Buffer.contents b

let contains str sub =
  let n = String.length str and m = String.length sub in
  let rec at k = k + m <= n && (String.sub str k m = sub || at (k + 1)) in
  at 0

let name_of = function
  | Expr.ALoc x | Expr.LVar x -> x
  | e -> Fmt.str "%a" Expr.pp e

let show_fix ~known fix =
  rename
    ~known:(List.map (fun (e, l) -> (name_of e, l)) known)
    (flat (Fmt.to_to_string Asrt.pp fix))

let show_fixes ~known fixes =
  String.concat " / " (List.map (show_fix ~known) fixes)

(* {1 Misses, fixes and retries} *)

(* The one failure [action] answers on [st]. *)
let failure label (st, p) action args =
  match run p (M.execute_action ~action_name:action st args) with
  | [ (Error e, _) ] -> Some e
  | l ->
      check
        (Fmt.str "%s: one failure, not %d branches" label (List.length l))
        false;
      None

(* [action] on [st] misses, with exactly the fixes [expected]; the fixes, for
   the retries. *)
let fixes label ?(known = []) sp action args ~expected =
  match failure label sp action args with
  | Some e ->
      check (label ^ ": a miss") (M.can_fix e);
      let fs = M.get_fixes e in
      check_eq (label ^ ": fixes") ~expected (show_fixes ~known fs);
      fs
  | None -> []

(* The states [fix] gives on [st]. The engine assumes a fix's facts first, then
   produces its resources and assumes its types in the fix's order, dropping a
   branch of a produce that a later type contradicts
   ([BiState.fix_list_apply]); assuming the types before the resources gives
   the same states. *)
let apply_fix (st, p) fix =
  let facts =
    List.filter_map
      (function
        | Asrt.Pure f -> Some f
        | _ -> None)
      fix
  in
  let types =
    List.concat_map
      (function
        | Asrt.Types tys ->
            List.filter_map
              (function
                | Expr.LVar x, t -> Some (x, t)
                | _ -> None)
              tys
        | _ -> [])
      fix
  in
  let p = { facts = p.facts @ facts; types = p.types @ types } in
  List.fold_left
    (fun sps atom ->
      match atom with
      | Asrt.Pure _ | Asrt.Types _ -> sps
      | Asrt.CorePred (name, ins, outs) ->
          List.concat_map
            (fun (st, p) -> run p (M.produce ~core_pred:name st (ins @ outs)))
            sps
      | _ -> failwith "apply_fix: not an atom of a fix")
    [ (st, p) ]
    fix

(* The one state [fix] gives on [st]. *)
let apply_fix1 label sp fix =
  match apply_fix sp fix with
  | [ sp ] -> Some sp
  | l ->
      check
        (Fmt.str "%s: one state after the fix, not %d" label (List.length l))
        false;
      None

(* [sp] with the facts [fs] added to its path *)
let assume (st, p) fs = (st, { p with facts = p.facts @ fs })

(* What [action] answers on the states [sps], one word per branch, sorted:
   [ok], [error], or [miss] with the fixes it is offered. *)
let outcomes_all ?(known = []) sps action args =
  List.concat_map
    (fun (st, p) -> run p (M.execute_action ~action_name:action st args))
    sps
  |> List.map (function
       | Ok _, _ -> "ok"
       | Error e, _ ->
           if M.can_fix e then "miss: " ^ show_fixes ~known (M.get_fixes e)
           else "error")
  |> List.sort String.compare |> String.concat " | "

let outcomes ?known sp action args = outcomes_all ?known [ sp ] action args

(* The location a fix's resources name, and the outs of its resource [name]. *)
let fix_location fix =
  List.find_map
    (function
      | Asrt.CorePred (_, loc :: _, _) -> Some loc
      | _ -> None)
    fix
  |> Option.get

let fix_out name fix =
  List.find_map
    (function
      | Asrt.CorePred (n, _, [ o ]) when String.equal n name -> Some o
      | _ -> None)
    fix
  |> Option.get

let nth_fix label fs k =
  match List.nth_opt fs k with
  | Some f -> Some f
  | None ->
      check (Fmt.str "%s: a fix number %d" label k) false;
      None

(* {1 A block the map does not hold} *)

let obj x = (x, Type.ObjectType)

(* [int x = *(int * )p], as [g] begins ([m1_load]): no block at [p]. The fix is
   the permission at a fresh level on a location of its own, stated to be
   [p]'s. Retried, the load errs below level 1 and otherwise misses the cells,
   on that location: the fact made it [p]'s. *)
let () =
  let sp = state ~p:(path ~types:[ obj "#p" ] []) [] in
  let args = [ s "int32"; lv "#p"; i 0 ] in
  let fs =
    fixes "m1_load" sp "mem_load" args
      ~expected:"<mem_perm>(#L1; #v1) * types(#v1 : Int) * (#p == #L1)"
  in
  match nth_fix "m1_load" fs 0 with
  | None -> ()
  | Some f1 ->
      let l = fix_location f1 in
      check_eq "m1_load, retried"
        ~expected:
          "error | miss: <mem_single>(l, 0i, \"int32\"; {{ \"int\", #v1 }}) * \
           types(#v1 : Int) * ((-2147483648i i<= #v1) and (#v1 i< \
           2147483648i))"
        (outcomes_all ~known:[ (l, "l") ] (apply_fix sp f1) "mem_load" args)

(* [g]'s load followed as the run follows it, at a level of at least 1: the
   permission, then the cells, then the value read. The cells' fix states the
   value's range, the test the load branches on, so the load reads the value as
   it is, on one path ([BiAbductionChecks.v] [g3_one_path]). *)
let () =
  let sp = state ~p:(path ~types:[ obj "#p" ] []) [] in
  let args = [ s "int32"; lv "#p"; i 0 ] in
  let ( let* ) = Option.bind in
  ignore
    (let* e1 = failure "g's load" sp "mem_load" args in
     let* f1 = nth_fix "g's load" (M.get_fixes e1) 0 in
     let* sp1 = apply_fix1 "g's load" sp f1 in
     let sp1 = assume sp1 [ Expr.Infix.(i 1 <= fix_out "mem_perm" f1) ] in
     let* e2 = failure "g's load, retried" sp1 "mem_load" args in
     let* f2 = nth_fix "g's load, retried" (M.get_fixes e2) 0 in
     check_eq "g's load, retried after the cells' fix" ~expected:"ok"
       (outcomes_all (apply_fix sp1 f2) "mem_load" args);
     Some ())

(* A store ([*p = v]) or [drop_perm] at a block the map does not hold
   ([m1_any_level]): the level asked for is not read, so the fix is the same. *)
let () =
  let sp = state ~p:(path ~types:[ obj "#p" ] []) [] in
  ignore
    (fixes "m1_any_level, store" sp "mem_store"
       [ s "int32"; lv "#p"; i 0; tint 1 ]
       ~expected:"<mem_perm>(#L1; #v1) * types(#v1 : Int) * (#p == #L1)");
  ignore
    (fixes "m1_any_level, drop_perm" sp "mem_dropperm"
       [ lv "#p"; s "Readable" ]
       ~expected:"<mem_perm>(#L1; #v1) * types(#v1 : Int) * (#p == #L1)")

(* [if (p != 0)], CompCert's weak validity, at a block the map does not hold
   ([m1_valid]): the bound, a fresh [n], on [p]'s location. The bi-abduction
   runtime does not ask the memory there, so only this check reaches it. *)
let () =
  let sp = state ~p:(path ~types:[ obj "#p" ] []) [] in
  ignore
    (fixes "m1_valid" sp "mem_weakvalidpointer"
       [ lv "#p"; i 0 ]
       ~expected:"<mem_bounds>(#L1; #v1) * types(#v1 : Int) * (#p == #L1)")

(* {1 A live block without the permission or the bound} *)

(* A block holding a bound alone ([m2_load]): the load misses its permission.
   The location is known, so the fix states no fact. *)
let () =
  let a = fresh_loc () in
  let sp = state [ ("mem_bounds", [ a; i 8 ]) ] in
  let args = [ s "int8unsigned"; a; i 0 ] in
  let known = [ (a, "a") ] in
  match
    fixes "m2_load" ~known sp "mem_load" args
      ~expected:"<mem_perm>(a; #v1) * types(#v1 : Int)"
  with
  | f :: _ ->
      check_eq "m2_load, retried"
        ~expected:
          "error | miss: <mem_single>(a, 0i, \"int8unsigned\"; {{ \"int\", #v1 \
           }}) * types(#v1 : Int) * ((0i i<= #v1) and (#v1 i< 256i))"
        (outcomes_all ~known (apply_fix sp f) "mem_load" args)
  | [] -> ()

(* [char c = p[1]; return p != 0;] ([m3_valid]): the block holds the level and
   the byte at 1, and no bound. The weak test at 0 asks for the byte at 0 or
   the one before it, neither held, so it misses the bound. *)
let () =
  let a = fresh_loc () in
  let sp =
    state
      [
        ("mem_perm", [ a; i 3 ]);
        ("mem_single", [ a; i 1; s "int8unsigned"; tint 0 ]);
      ]
  in
  let known = [ (a, "a") ] in
  match
    fixes "m3_valid" ~known sp "mem_weakvalidpointer"
      [ a; i 0 ]
      ~expected:"<mem_bounds>(a; #v1) * types(#v1 : Int)"
  with
  | f :: _ ->
      check_eq "m3_valid, retried" ~expected:"ok"
        (outcomes_all ~known (apply_fix sp f) "mem_weakvalidpointer" [ a; i 0 ])
  | [] -> ()

(* {1 Loads and stores missing their cells} *)

(* [g]'s load after the permission's fix ([m4_load_size]), and with a bound
   held ([m5_load_cell]): an [int] of a fresh integer in the [int] range. The
   single answers CSE's [single_at vp "int32" fx], the range its
   [sin_range fx int32]. *)
let () =
  let a = fresh_loc () in
  let known = [ (a, "a") ] in
  let args = [ s "int32"; a; i 0 ] in
  let expected =
    "<mem_single>(a, 0i, \"int32\"; {{ \"int\", #v1 }}) * types(#v1 : Int) * \
     ((-2147483648i i<= #v1) and (#v1 i< 2147483648i))"
  in
  ignore
    (fixes "m4_load_size" ~known
       (state [ ("mem_perm", [ a; i 3 ]) ])
       "mem_load" args ~expected);
  ignore
    (fixes "m5_load_cell" ~known
       (state [ ("mem_perm", [ a; i 3 ]); ("mem_bounds", [ a; i 8 ]) ])
       "mem_load" args ~expected)

(* [long l(long *p) { return *p; }] ([m4_load_ptr_chunk]): "int64" is the
   pointer chunk, so the value is a pointer, then an integer in the signed
   64-bit range, CSE's [sin_range fx pointer_chunk]. The pointer is any pointer:
   a location variable and an offset in [\[0, 2^64)]. *)
let () =
  let a = fresh_loc () in
  let known = [ (a, "a") ] in
  let sp = state [ ("mem_perm", [ a; i 3 ]) ] in
  let args = [ s "int64"; a; i 0 ] in
  let fs =
    fixes "m4_load_ptr_chunk" ~known sp "mem_load" args
      ~expected:
        "<mem_single>(a, 0i, \"int64\"; {{ #v1, #v2 }}) * types(#v1 : Obj, #v2 \
         : Int) * ((0i i<= #v2) and (#v2 i< 18446744073709551616i)) / \
         <mem_single>(a, 0i, \"int64\"; {{ \"long\", #v1 }}) * types(#v1 : \
         Int) * ((-9223372036854775808i i<= #v1) and (#v1 i< \
         9223372036854775808i))"
  in
  (* each is read as it is: the pointer, and the integer in its range *)
  List.iteri
    (fun k (f, expected) ->
      check_eq
        (Fmt.str "m4_load_ptr_chunk, retried after fix %d" k)
        ~expected
        (outcomes_all ~known (apply_fix sp f) "mem_load" args))
    (List.combine fs [ "ok"; "ok" ])

(* [void s(int *p) { *p = 1; }] ([m6_store_size]) and with a bound held
   ([m7_store_cell]): an [int] of a fresh integer in the [int] range, as the
   load's, or undefined bytes, CSE's [undef_at vp (o(p) + 4)]. *)
let () =
  let a = fresh_loc () in
  let known = [ (a, "a") ] in
  let args = [ s "int32"; a; i 0; tint 1 ] in
  let expected =
    "<mem_single>(a, 0i, \"int32\"; {{ \"int\", #v1 }}) * types(#v1 : Int) * \
     ((-2147483648i i<= #v1) and (#v1 i< 2147483648i)) / <mem_hole>(a, 0i, 4i)"
  in
  let sp = state [ ("mem_perm", [ a; i 3 ]) ] in
  let fs = fixes "m6_store_size" ~known sp "mem_store" args ~expected in
  List.iteri
    (fun k f ->
      check_eq
        (Fmt.str "m6_store_size, retried after fix %d" k)
        ~expected:"ok"
        (outcomes_all ~known (apply_fix sp f) "mem_store" args))
    fs;
  ignore
    (fixes "m7_store_cell" ~known
       (state [ ("mem_perm", [ a; i 3 ]); ("mem_bounds", [ a; i 8 ]) ])
       "mem_store" args ~expected)

(* A cell of a block whose location is a variable, as an allocation's is, at an
   aligned offset the path names ([fresh_key_cell]). CSE's resources name a
   pointer, so its fix pins a fresh one by its key and its offset
   ([k(p) = loc], [o(p) = o]). The port's resources name a location and an
   offset: the fix names the block's location, which the path ties to [#loc],
   and [#o] itself. The rest is the load's fix. *)
let () =
  let o = lv "#o" in
  let sp =
    state
      ~p:
        (path
           ~types:[ obj "#loc"; ("#o", Type.IntType) ]
           Expr.Infix.
             [
               i 0 <= o;
               o < Expr.int_z (Z.shift_left Z.one 64);
               Expr.BinOp (o, IMod, i 4) == i 0;
             ])
      [ ("mem_perm", [ lv "#loc"; i 3 ]) ]
  in
  let args = [ s "int32"; lv "#loc"; lv "#o" ] in
  (* the location the map keys the block at, which the produce tied to [#loc] *)
  let l =
    List.find_map
      (function
        | Expr.BinOp (LVar "#loc", Equal, l) -> Some l
        | _ -> None)
      (snd sp).facts
    |> Option.get
  in
  let known = [ (l, "l") ] in
  match
    fixes "fresh_key_cell" ~known sp "mem_load" args
      ~expected:
        "<mem_single>(l, #o, \"int32\"; {{ \"int\", #v1 }}) * types(#v1 : Int) \
         * ((-2147483648i i<= #v1) and (#v1 i< 2147483648i))"
  with
  | f :: _ ->
      check_eq "fresh_key_cell, retried" ~expected:"ok"
        (outcomes_all ~known (apply_fix sp f) "mem_load" args)
  | [] -> ()

(* The range of each integer chunk, as a load's fix states it: [lo <= x < hi]
   for CSE's [(lo - 1) < x < hi] with the literals of its [chunk_lo] and
   [chunk_hi]. *)
let () =
  List.iter
    (fun (ch, lo, hi) ->
      let a = fresh_loc () in
      ignore
        (fixes ("the range at " ^ ch)
           ~known:[ (a, "a") ]
           (state [ ("mem_perm", [ a; i 3 ]) ])
           "mem_load"
           [ s ch; a; i 0 ]
           ~expected:
             (Fmt.str
                "<mem_single>(a, 0i, \"%s\"; {{ \"int\", #v1 }}) * types(#v1 : \
                 Int) * ((%si i<= #v1) and (#v1 i< %si))"
                ch lo hi)))
    [
      ("int8signed", "-128", "128");
      ("int8unsigned", "0", "256");
      ("int16signed", "-32768", "32768");
      ("int16unsigned", "0", "65536");
      ("int32", "-2147483648", "2147483648");
    ]

(* {1 free} *)

(* [void h(char *p) { free(p); }] ([m8_free_absent]): no block at [p]. The fix
   is the permission and the bound, on a location stated to be [p]'s. Retried,
   [free] errs below level 3, frees a block of size 0, and otherwise misses the
   whole block as one gap; retried after that gap's fix, it frees. *)
let () =
  let sp = state ~p:(path ~types:[ obj "#p" ] []) [] in
  let args = [ lv "#p" ] in
  let ( let* ) = Option.bind in
  ignore
    (let* f =
       nth_fix "m8_free_absent"
         (fixes "m8_free_absent" sp "mem_free" args
            ~expected:
              "<mem_perm>(#L1; #v1) * types(#v1 : Int) * <mem_bounds>(#L1; \
               #v2) * types(#v2 : Int) * (#p == #L1)")
         0
     in
     let l = fix_location f and n = fix_out "mem_bounds" f in
     let known = [ (l, "l"); (n, "n") ] in
     let* sp = apply_fix1 "m8_free_absent" sp f in
     check_eq "m8_free_absent, retried"
       ~expected:
         "error | miss: <mem_hole>(l, 0i, n) / <mem_array>(l, 0i, n, \
          \"int8unsigned\"; #v1) * types(#v1 : List) | ok"
       (outcomes ~known sp "mem_free" args);
     let sp = assume sp Expr.Infix.[ i 3 <= fix_out "mem_perm" f; i 0 < n ] in
     let* e = failure "m8_free_absent, the gap" sp "mem_free" args in
     let* gap = nth_fix "m8_free_absent, the gap" (M.get_fixes e) 0 in
     check_eq "m8_free_absent, retried after the gap's fix" ~expected:"ok"
       (outcomes_all ~known (apply_fix sp gap) "mem_free" args);
     Some ())

(* [g]'s [free] ([m9_g_bounds]): the permission and a wholly owned tree, and no
   bound, so the report asks for the bound alone. Retried, [free] frees under
   [n = 4] and otherwise misses the tail. *)
let () =
  let a = fresh_loc () in
  let sp =
    state
      [
        ("mem_perm", [ a; i 3 ]); ("mem_single", [ a; i 0; s "int32"; tint 5 ]);
      ]
  in
  match
    fixes "m9_g_bounds"
      ~known:[ (a, "a") ]
      sp "mem_free" [ a ] ~expected:"<mem_bounds>(a; #v1) * types(#v1 : Int)"
  with
  | f :: _ ->
      let n = fix_out "mem_bounds" f in
      check_eq "m9_g_bounds, retried"
        ~expected:
          "miss: <mem_hole>(a, 4i, n) / <mem_array>(a, 4i, (n i- 4i), \
           \"int8unsigned\"; #v1) * types(#v1 : List) | ok"
        (outcomes_all
           ~known:[ (a, "a"); (n, "n") ]
           (apply_fix sp f) "mem_free" [ a ])
  | [] -> ()

(* [g]'s [free] after the bound's fix ([m9_g_tail]): under a bound [n] past the
   [int], the tail is a gap, undefined bytes or a byte array over [\[4, n)].
   After the first fix [free] succeeds on two branches: the tree's root joins
   the [int] and the undefined tail into one run where the tail's width
   divides 4, and keeps them side by side otherwise. *)
let () =
  let a = fresh_loc () in
  let n = lv "#n" in
  let sp =
    state
      ~p:(path ~types:[ ("#n", Type.IntType) ] [ Expr.Infix.(i 4 < n) ])
      [
        ("mem_perm", [ a; i 3 ]);
        ("mem_single", [ a; i 0; s "int32"; tint 5 ]);
        ("mem_bounds", [ a; n ]);
      ]
  in
  let known = [ (a, "a") ] in
  let fs =
    fixes "m9_g_tail" ~known sp "mem_free" [ a ]
      ~expected:
        "<mem_hole>(a, 4i, #n) / <mem_array>(a, 4i, (#n i- 4i), \
         \"int8unsigned\"; #v1) * types(#v1 : List)"
  in
  List.iteri
    (fun k f ->
      check_eq
        (Fmt.str "m9_g_tail, retried after fix %d" k)
        ~expected:(if k = 0 then "ok | ok" else "ok")
        (outcomes_all ~known (apply_fix sp f) "mem_free" [ a ]))
    fs

(* [f]'s [free] ([m9_f_bounds_gap]): a [short] at [\[2, 4)], below which the
   tree owns nothing, and no bound. The report asks for the bound and the gap
   [\[0, 2)], whose width is the literal 2. *)
let () =
  let a = fresh_loc () in
  ignore
    (fixes "m9_f_bounds_gap"
       ~known:[ (a, "a") ]
       (state
          [
            ("mem_perm", [ a; i 3 ]);
            ("mem_single", [ a; i 2; s "int16signed"; tint 5 ]);
          ])
       "mem_free" [ a ]
       ~expected:
         "<mem_bounds>(a; #v1) * types(#v1 : Int) * <mem_hole>(a, 0i, 2i) / \
          <mem_bounds>(a; #v1) * types(#v1 : Int) * <mem_array>(a, 0i, 2i, \
          \"int8unsigned\"; #v2) * types(#v2 : List)")

(* [f]'s [free], retried ([m9_f_tail]): under [4 < n] the tail is a gap. *)
let () =
  let a = fresh_loc () in
  let n = lv "#n" in
  ignore
    (fixes "m9_f_tail"
       ~known:[ (a, "a") ]
       (state
          ~p:(path ~types:[ ("#n", Type.IntType) ] [ Expr.Infix.(i 4 < n) ])
          [
            ("mem_perm", [ a; i 3 ]);
            ("mem_hole", [ a; i 0; i 2 ]);
            ("mem_single", [ a; i 2; s "int16signed"; tint 5 ]);
            ("mem_bounds", [ a; n ]);
          ])
       "mem_free" [ a ]
       ~expected:
         "<mem_hole>(a, 4i, #n) / <mem_array>(a, 4i, (#n i- 4i), \
          \"int8unsigned\"; #v1) * types(#v1 : List)")

(* [if (p != 0) free(p);] ([m9_perm_gap]): the comparison's fix gave the bound
   alone, so [free] asks for the permission and, under [0 < n], the whole of
   [\[0, n)], a byte array of [n] bytes. *)
let () =
  let a = fresh_loc () in
  let n = lv "#n" in
  ignore
    (fixes "m9_perm_gap"
       ~known:[ (a, "a") ]
       (state
          ~p:(path ~types:[ ("#n", Type.IntType) ] [ Expr.Infix.(i 0 < n) ])
          [ ("mem_bounds", [ a; n ]) ])
       "mem_free" [ a ]
       ~expected:
         "<mem_perm>(a; #v1) * types(#v1 : Int) * <mem_hole>(a, 0i, #n) / \
          <mem_perm>(a; #v1) * types(#v1 : Int) * <mem_array>(a, 0i, #n, \
          \"int8unsigned\"; #v2) * types(#v2 : List)")

(* the same report's branch under [0 = n] ([m9_perm_only]): the permission
   alone *)
let () =
  let a = fresh_loc () in
  ignore
    (fixes "m9_perm_only"
       ~known:[ (a, "a") ]
       (state [ ("mem_bounds", [ a; i 0 ]) ])
       "mem_free" [ a ] ~expected:"<mem_perm>(a; #v1) * types(#v1 : Int)")

(* A covered block is freed, so no report asks for nothing ([m9_nothing]). *)
let () =
  let a = fresh_loc () in
  check_eq "m9_nothing: a covered block is freed" ~expected:"ok"
    (outcomes
       (state
          [
            ("mem_perm", [ a; i 3 ]);
            ("mem_bounds", [ a; i 4 ]);
            ("mem_single", [ a; i 0; s "int32"; tint 5 ]);
          ])
       "mem_free" [ a ])

(* {1 The move} *)

(* [void m(char *d, char *s) { memcpy(d, s, 4); }] from no precondition, one
   miss after another: the source's permission on a location stated to be
   [s]'s ([m10_move_absent]), its cells ([m12_move_cells]), the destination's
   permission on a location stated to be [d]'s ([m13_move_dst_absent]), its
   cells ([m13_move_dst_cells]), and then the copy. Each retry is followed at
   the level its window needs; below it, the move errs. *)
let () =
  let sp = state ~p:(path ~types:[ obj "#d"; obj "#s" ] []) [] in
  let args = [ lv "#d"; i 0; lv "#s"; i 0; i 4 ] in
  let step label sp ~expected ~fix ~level =
    let ( let* ) = Option.bind in
    let* e = failure label sp "mem_move" args in
    check (label ^ ": a miss") (M.can_fix e);
    let fs = M.get_fixes e in
    check_eq (label ^ ": fixes") ~expected (show_fixes ~known:[] fs);
    let* f = nth_fix label fs fix in
    let* sp = apply_fix1 label sp f in
    match level with
    | Some th -> Some (assume sp [ Expr.Infix.(i th <= fix_out "mem_perm" f) ])
    | None -> Some sp
  in
  let ( let* ) = Option.bind in
  let result =
    let* sp =
      step "m10_move_absent" sp ~fix:0 ~level:(Some 1)
        ~expected:"<mem_perm>(#L1; #v1) * types(#v1 : Int) * (#s == #L1)"
    in
    let* sp =
      step "m12_move_cells" sp ~fix:0 ~level:None
        ~expected:
          "<mem_hole>(#L1, 0i, 4i) / <mem_array>(#L1, 0i, 4i, \
           \"int8unsigned\"; #v1) * types(#v1 : List)"
    in
    let* sp =
      step "m13_move_dst_absent" sp ~fix:0 ~level:(Some 2)
        ~expected:"<mem_perm>(#L1; #v1) * types(#v1 : Int) * (#d == #L1)"
    in
    let* sp =
      step "m13_move_dst_cells" sp ~fix:0 ~level:None
        ~expected:
          "<mem_hole>(#L1, 0i, 4i) / <mem_array>(#L1, 0i, 4i, \
           \"int8unsigned\"; #v1) * types(#v1 : List)"
    in
    Some (outcomes sp "mem_move" args)
  in
  check_eq "memcpy from no precondition: the copy" ~expected:"ok"
    (Option.value ~default:"(stopped)" result)

(* The source holds a bound alone ([m11_move_perm]): its permission, on a known
   location, with no fact. *)
let () =
  let a = fresh_loc () in
  ignore
    (fixes "m11_move_perm"
       ~known:[ (a, "a") ]
       (state ~p:(path ~types:[ obj "#d" ] []) [ ("mem_bounds", [ a; i 8 ]) ])
       "mem_move"
       [ lv "#d"; i 0; a; i 0; i 4 ]
       ~expected:"<mem_perm>(a; #v1) * types(#v1 : Int)")

(* {1 Failures with no fix} *)

(* A move with the wrong arguments is the program's error, with no fix. *)
let () =
  match failure "move, wrong arguments" (state []) "mem_move" [ i 0 ] with
  | Some e -> check "move, wrong arguments: no fix" (not (M.can_fix e))
  | None -> ()

(* {1 Aborts in bi-abduction} *)

let block_full () =
  let a = fresh_loc () in
  ( a,
    state
      [
        ("mem_perm", [ a; i 3 ]);
        ("mem_bounds", [ a; i 8 ]);
        ("mem_zeros", [ a; i 0; i 8 ]);
      ] )

(* Each of these aborts: a load whose chunk is not a literal (the block
   declines, [sbe_lookup_abort_str]), a [drop_perm] to a level that is not a
   literal ([PS_drop_abort_level]), and an allocation whose low end is not 0.
   Outside bi-abduction each is a failure with no fix; in bi-abduction the path
   vanishes ([abort_map]: an abort has no fix and gives no specification). *)
let () =
  let a, sp = block_full () in
  let aborts =
    [
      ("a load at a chunk not a literal", "mem_load", [ lv "#c"; a; i 0 ]);
      ("drop_perm to a symbolic level", "mem_dropperm", [ a; lv "#lvl" ]);
      ("an allocation not from 0", "mem_alloc", [ i 1; i 4 ]);
    ]
  in
  let sp =
    ( fst sp,
      {
        (snd sp) with
        types = [ ("#c", Type.StringType); ("#lvl", Type.IntType) ];
      } )
  in
  List.iter
    (fun (label, action, args) ->
      (match failure (label ^ ", verification") sp action args with
      | Some e -> check (label ^ ", verification: no fix") (not (M.can_fix e))
      | None -> ());
      check_eq
        (label ^ ", bi-abduction: vanishes")
        ~expected:""
        (in_mode Gillian.Utils.Exec_mode.BiAbduction (fun () ->
             outcomes sp action args)))
    aborts

(* An error is not an abort: in bi-abduction a load below its level still
   fails, with no fix. *)
let () =
  let a = fresh_loc () in
  let sp = state [ ("mem_perm", [ a; i 0 ]); ("mem_bounds", [ a; i 8 ]) ] in
  check_eq "a load below its level, bi-abduction: an error" ~expected:"error"
    (in_mode Gillian.Utils.Exec_mode.BiAbduction (fun () ->
         outcomes sp "mem_load" [ s "int8unsigned"; a; i 0 ]))

(* {1 How a failure prints and recovers} *)

(* A block action's failure prints as the map's error and recovers as it does,
   by unfolding at the block; a move's prints as the move's error. The index
   they carry for the fix's facts is not shown. *)
let () =
  let a = fresh_loc () in
  let st, p = state [ ("mem_bounds", [ a; i 8 ]) ] in
  (match
     failure "printing, a load" (st, p) "mem_load" [ s "int8unsigned"; a; i 0 ]
   with
  | Some e ->
      let printed = flat (Fmt.to_to_string M.pp_err e) in
      check "a load's failure prints as the map's"
        (String.starts_with
           ~prefix:
             "(Product.Make.E1 (ActionAdder.Make.BaseErr \
              (PMap.MakeOpen.SubError"
           printed);
      check "a load's failure recovers at the block"
        ((M.get_recovery_tactic st e).try_unfold = Some [ a ])
  | None -> ());
  match
    failure "printing, a move" (st, p) "mem_move" [ a; i 0; a; i 0; i 4 ]
  with
  | Some e ->
      let printed = flat (Fmt.to_to_string M.pp_err e) in
      check "a move's failure prints as the move's"
        (String.starts_with
           ~prefix:"(Product.Make.E1 (ActionAdder.Make.AddedErr" printed
        && not (contains printed "With_index"))
  | None -> ()

(* {1 The stack without levels} *)

module Choice = Cse_memory.Stacks.Choice
module StackChoice = C3gil_lib.StackChoice

(* The stack chosen for a run ([StackChoice.stack_for]): bi-abduction of a
   program with no variable runs without levels, unless [--full-stack] is given
   or [--allocated-functions] gives a function a block; every other mode keeps
   the full stack. *)
let () =
  let module G = Cse_memory.Global_env in
  let fn = G.add_fundef G.empty (ALoc.alloc ()) "f" in
  let var = G.add_globvar fn (ALoc.alloc ()) "x" in
  let literal =
    G.add_globvar G.empty (ALoc.alloc ()) "string_literal____stringlit_1"
  in
  let stack mode genv =
    StackChoice.stack_name (fst (StackChoice.stack_for mode genv))
  in
  let bi = Gillian.Utils.Exec_mode.BiAbduction in
  let with_ref r v f =
    let saved = !r in
    r := v;
    Fun.protect ~finally:(fun () -> r := saved) f
  in
  check_eq "the stack, act, no symbol" ~expected:"CompCertNoGlobals"
    (stack bi G.empty);
  check_eq "the stack, act, a function" ~expected:"CompCertNoGlobals"
    (stack bi fn);
  check_eq "the stack, act, a variable" ~expected:"CompCert" (stack bi var);
  check_eq "the stack, act, a string literal" ~expected:"CompCert"
    (stack bi literal);
  check_eq "the stack, act, a function under --allocated-functions"
    ~expected:"CompCert"
    (with_ref C3gil_lib.Config.allocated_functions true (fun () -> stack bi fn));
  check_eq "the stack, act, --full-stack" ~expected:"CompCert"
    (with_ref StackChoice.full_stack true (fun () -> stack bi G.empty));
  List.iter
    (fun (name, mode) ->
      check_eq ("the stack, " ^ name) ~expected:"CompCert" (stack mode G.empty))
    Gillian.Utils.Exec_mode.
      [
        ("verification", Verification);
        ("symbolic testing", Symbolic);
        ("concrete execution", Concrete);
      ]

(* A state of the stack without levels, built as [state] builds one. [M.init]
   chooses the stack for the mode the checks run in; [M.clear] makes a state of
   the stack [Choice.current] names. *)
let initial = M.init Cse_memory.Global_env.empty

let small_state ?(p = path []) resources =
  List.fold_left
    (fun sp (name, args) -> produce sp name args)
    (M.clear initial, p)
    resources

let on_small_stack f =
  let saved = !Choice.current in
  Choice.current := Choice.No_level;
  Fun.protect ~finally:(fun () -> Choice.current := saved) f

(* The stack's refusals: a step that needs a level is refused, saying so,
   rather than answered as if the level were there. A produce has no failure to
   return, so it raises; an action or a consume aborts, so outside bi-abduction
   it fails with no fix, and in bi-abduction the action's path vanishes. *)
let refused label f =
  match f () with
  | _ -> check (label ^ ": refused") false
  | exception Failure msg ->
      check
        (label ^ ": refused, naming --full-stack")
        (contains msg "--full-stack")

let refused_abort label e =
  check (label ^ ": no fix") (not (M.can_fix e));
  check
    (label ^ ": naming --full-stack")
    (contains (flat (Fmt.to_to_string M.pp_err e)) "--full-stack")

(* With no level, [m1_load]'s load and store at no block miss their cells at
   once, as the full stack's do once the permission is held, and
   [m8_free_absent]'s [free] the bound alone ([move_miss_fixes] and [pfree_step]
   with the level left out). *)
let () =
  on_small_stack (fun () ->
      let sp = small_state ~p:(path ~types:[ obj "#p" ] []) [] in
      ignore
        (fixes "no level, m1_load" sp "mem_load"
           [ s "int32"; lv "#p"; i 0 ]
           ~expected:
             "<mem_single>(#L1, 0i, \"int32\"; {{ \"int\", #v1 }}) * types(#v1 \
              : Int) * ((-2147483648i i<= #v1) and (#v1 i< 2147483648i)) * (#p \
              == #L1)");
      ignore
        (fixes "no level, m1_any_level, store" sp "mem_store"
           [ s "int32"; lv "#p"; i 0; tint 1 ]
           ~expected:
             "<mem_single>(#L1, 0i, \"int32\"; {{ \"int\", #v1 }}) * types(#v1 \
              : Int) * ((-2147483648i i<= #v1) and (#v1 i< 2147483648i)) * (#p \
              == #L1) / <mem_hole>(#L1, 0i, 4i) * (#p == #L1)");
      ignore
        (fixes "no level, m8_free_absent" sp "mem_free"
           [ lv "#p" ]
           ~expected:"<mem_bounds>(#L1; #v1) * types(#v1 : Int) * (#p == #L1)");
      (* A block held nothing of is missed before the block refuses an access,
         as the full stack misses its level there: a load at an offset not
         aligned to its chunk misses, fixed by the bound, and the load retried
         errs, on one path. A load at an offset of either kind branches on the
         block's test: the misaligned side misses the same way, the aligned
         side its cells, as [m1_load]. *)
      let misaligned = [ s "int32"; lv "#p"; i 1 ] in
      (match
         nth_fix "no level, a misaligned load at no block"
           (fixes "no level, a misaligned load at no block" sp "mem_load"
              misaligned
              ~expected:
                "<mem_bounds>(#L1; #v1) * types(#v1 : Int) * (#p == #L1)")
           0
       with
      | Some f ->
          check_eq "no level, the misaligned load, retried after the bound"
            ~expected:"error"
            (outcomes_all (apply_fix sp f) "mem_load" misaligned)
      | None -> ());
      ignore
        (fixes "no level, a misaligned store at no block" sp "mem_store"
           [ s "int32"; lv "#p"; i 1; tint 1 ]
           ~expected:"<mem_bounds>(#L1; #v1) * types(#v1 : Int) * (#p == #L1)");
      check_eq "no level, a load at an offset of either kind, at no block"
        ~expected:
          "miss: <mem_bounds>(#L1; #v1) * types(#v1 : Int) * (#p == #L1) | \
           miss: <mem_single>(#L1, (((#o i% 18446744073709551616i) i+ \
           18446744073709551616i) i% 18446744073709551616i), \"int32\"; {{ \
           \"int\", #v1 }}) * types(#v1 : Int) * ((-2147483648i i<= #v1) and \
           (#v1 i< 2147483648i)) * (#p == #L1)"
        (outcomes
           (small_state
              ~p:(path ~types:[ obj "#p"; ("#o", Type.IntType) ] [])
              [])
           "mem_load"
           [ s "int32"; lv "#p"; lv "#o" ]);
      (* At a freed block the access is a use after free, whatever its offset.
         An offset of either kind branches on the block's alignment test, as
         at no block, and each side is the use after free. *)
      (let b = fresh_loc () in
       match
         failure "no level, a misaligned load at a freed block"
           (small_state [ ("mem_freed", [ b ]) ])
           "mem_load"
           [ s "int32"; b; i 1 ]
       with
       | Some e ->
           check
             "no level, a misaligned load at a freed block: a use after free"
             (contains (flat (Fmt.to_to_string M.pp_err e)) "Use_after_free")
       | None -> ());
      (let b = fresh_loc () in
       let st, p =
         small_state
           ~p:(path ~types:[ ("#o", Type.IntType) ] [])
           [ ("mem_freed", [ b ]) ]
       in
       let cause = function
         | Ok _, _ -> "ok"
         | Error e, _ ->
             if contains (flat (Fmt.to_to_string M.pp_err e)) "Use_after_free"
             then "use after free"
             else "another error"
       in
       check_eq "no level, a load at an offset of either kind, at a freed block"
         ~expected:"use after free | use after free"
         (run p
            (M.execute_action ~action_name:"mem_load" st
               [ s "int32"; b; lv "#o" ])
         |> List.map cause |> String.concat " | "));
      (* [memcpy(d, s, 4)] from no precondition, as [m10_move_absent] to
         [m13_move_dst_cells] run on the full stack: each absent window misses
         its cells at once, undefined bytes or a byte array, on a location
         stated to be the pointer's; then the copy. *)
      let args = [ lv "#d"; i 0; lv "#s"; i 0; i 4 ] in
      let sp = small_state ~p:(path ~types:[ obj "#d"; obj "#s" ] []) [] in
      let move_step label sp ~expected =
        let fs = fixes label sp "mem_move" args ~expected in
        Option.bind (nth_fix label fs 0) (apply_fix1 label sp)
      in
      let ( let* ) = Option.bind in
      check_eq "no level, memcpy from no precondition: the copy" ~expected:"ok"
        (Option.value ~default:"(stopped)"
           (let* sp =
              move_step "no level, the source absent" sp
                ~expected:
                  "<mem_hole>(#L1, 0i, 4i) * (#s == #L1) / <mem_array>(#L1, \
                   0i, 4i, \"int8unsigned\"; #v1) * types(#v1 : List) * (#s == \
                   #L1)"
            in
            let* sp =
              move_step "no level, the destination absent" sp
                ~expected:
                  "<mem_hole>(#L1, 0i, 4i) * (#d == #L1) / <mem_array>(#L1, \
                   0i, 4i, \"int8unsigned\"; #v1) * types(#v1 : List) * (#d == \
                   #L1)"
            in
            Some (outcomes sp "mem_move" args)));
      let a = fresh_loc () in
      let sp = small_state [ ("mem_bounds", [ a; i 8 ]) ] in
      (match
         failure "no level, dropperm" sp "mem_dropperm" [ a; s "Readable" ]
       with
      | Some e -> refused_abort "no level, dropperm" e
      | None -> ());
      check_eq "no level, dropperm, bi-abduction: vanishes" ~expected:""
        (in_mode Gillian.Utils.Exec_mode.BiAbduction (fun () ->
             outcomes sp "mem_dropperm" [ a; s "Readable" ]));
      refused "no level, a permission produced" (fun () ->
          run (snd sp) (M.produce ~core_pred:"mem_perm" (fst sp) [ a; i 3 ]));
      match run (snd sp) (M.consume ~core_pred:"mem_perm" (fst sp) [ a ]) with
      | [ (Error e, _) ] -> refused_abort "no level, a permission consumed" e
      | l ->
          check
            (Fmt.str "no level, a permission consumed: one failure, not %d"
               (List.length l))
            false)

let () =
  Fmt.pr "%d passed, %d failed@." !passes !failures;
  if !failures > 0 then exit 1
