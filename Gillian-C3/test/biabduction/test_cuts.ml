(* Checks of the cuts bi-abduction may make ([Cse_memory.Cse_states.Cuts]), on
   the memory ([C3gil_lib.MonadicSMemory]), run against Gillian's solver. For
   each of [--assume-aligned], [--assume-level] and [--assume-no-wrap]:
   - in bi-abduction, a test whose passing side is satisfiable takes that side
     alone, and the path it continues on holds the passing side's fact;
   - a failure that is certain still errs;
   - outside bi-abduction the flag changes nothing, and the mode refuses it.
   Without a flag the same actions take both sides. A check that fails prints
   FAIL and the program exits with 1. *)

open Gil_syntax
open Monadic
module M = C3gil_lib.MonadicSMemory
module Cuts = Cse_memory.Cse_states.Cuts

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

(* [f] with the flag [r] set *)
let with_flag r f =
  r := true;
  Fun.protect ~finally:(fun () -> r := false) f

let bi = Gillian.Utils.Exec_mode.BiAbduction
let ver = Gillian.Utils.Exec_mode.Verification

(* [action] on [sp]: one word per branch, sorted, [ok] or [error], each with the
   path it continues on *)
let outcomes (st, p) action args =
  run p (M.execute_action ~action_name:action st args)
  |> List.map (fun (r, p) ->
         ( (match r with
           | Ok _ -> "ok"
           | Error _ -> "error"),
           p ))
  |> List.sort (fun (a, _) (b, _) -> String.compare a b)

let words os = String.concat " | " (List.map fst os)

(* Whether the path holds [f]: its negation is unsatisfiable on the path *)
let holds p f =
  match
    Delayed.resolve ~curr_pc:(pc_of p) (Delayed.check_sat (Expr.Infix.not f))
  with
  | [ b ] -> not (Branch.value b)
  | _ -> false

let o = lv "#o"
let q = lv "#q"

let int_path ?(facts = []) xs =
  path ~types:(List.map (fun x -> (x, Type.IntType)) xs) facts

(* A block at level 3 with a bound of 8 and zeros over it *)
let zero_block ?(p = path []) ?(level = i 3) a =
  state ~p
    [
      ("mem_perm", [ a; level ]);
      ("mem_bounds", [ a; i 8 ]);
      ("mem_zeros", [ a; i 0; i 8 ]);
    ]

(* {1 [--assume-aligned]} *)

(* A load of an [int] at an offset [o] in [\[0, 3\]]: aligned or not without the
   flag; with it, aligned alone, the path stating [o mod 4 == 0]. *)
let () =
  let a = fresh_loc () in
  let p = int_path [ "#o" ] ~facts:Expr.Infix.[ i 0 <= o; o <= i 3 ] in
  let sp = zero_block ~p a in
  let args = [ s "int32"; a; o ] in
  let aligned = Expr.Infix.(Expr.imod o (i 4) == i 0) in
  check_eq "aligned, no flag" ~expected:"error | ok"
    (words (in_mode bi (fun () -> outcomes sp "mem_load" args)));
  let os =
    in_mode bi (fun () ->
        with_flag Cuts.aligned (fun () -> outcomes sp "mem_load" args))
  in
  check_eq "aligned, flag: the aligned side alone" ~expected:"ok" (words os);
  List.iter
    (fun (_, p) ->
      check "aligned, flag: the path states the alignment" (holds p aligned))
    os;
  check_eq "aligned, flag: a certain misalignment errs" ~expected:"error"
    (words
       (in_mode bi (fun () ->
            with_flag Cuts.aligned (fun () ->
                outcomes sp "mem_load" [ s "int32"; a; i 2 ]))));
  check_eq "aligned, flag outside bi-abduction: inert" ~expected:"error | ok"
    (words
       (in_mode ver (fun () ->
            with_flag Cuts.aligned (fun () -> outcomes sp "mem_load" args))))

(* {1 [--assume-level]} *)

(* A load, a store and [free] on a block at a level [q >= 0]: below the
   threshold or not without the flag; with it, the level reaching the threshold
   alone, the path stating it. *)
let () =
  let a = fresh_loc () in
  let p = int_path [ "#q" ] ~facts:Expr.Infix.[ i 0 <= q ] in
  let sp = zero_block ~p ~level:q a in
  let cases =
    [
      ("load", "mem_load", [ s "int32"; a; i 0 ], 1);
      ( "store",
        "mem_store",
        [ s "int32"; a; i 0; Expr.EList [ s "int"; i 1 ] ],
        2 );
      ("free", "mem_free", [ a ], 3);
    ]
  in
  List.iter
    (fun (name, action, args, th) ->
      check_eq
        (Fmt.str "level, %s, no flag" name)
        ~expected:"error | ok"
        (words (in_mode bi (fun () -> outcomes sp action args)));
      let os =
        in_mode bi (fun () ->
            with_flag Cuts.level (fun () -> outcomes sp action args))
      in
      check_eq
        (Fmt.str "level, %s, flag: the level reached alone" name)
        ~expected:"ok" (words os);
      List.iter
        (fun (_, p) ->
          check
            (Fmt.str "level, %s, flag: the path states the level" name)
            (holds p Expr.Infix.(i th <= q)))
        os;
      check_eq
        (Fmt.str "level, %s, flag outside bi-abduction: inert" name)
        ~expected:"error | ok"
        (words
           (in_mode ver (fun () ->
                with_flag Cuts.level (fun () -> outcomes sp action args)))))
    cases;
  (* a level that cannot reach the threshold still errs *)
  let a0 = fresh_loc () in
  let sp0 = zero_block ~level:(i 0) a0 in
  check_eq "level, flag: a certain low level errs" ~expected:"error"
    (words
       (in_mode bi (fun () ->
            with_flag Cuts.level (fun () ->
                outcomes sp0 "mem_load" [ s "int32"; a0; i 0 ]))))

(* {1 [--assume-no-wrap]} *)

(* A load at an offset [o] the path does not bound: without the flag the offset
   is wrapped and the path learns nothing of [o]'s range; with it, the path
   states [0 <= o < 2^64]. An offset that is surely negative is wrapped as
   without the flag, and the path states no range. *)
let () =
  let a = fresh_loc () in
  let modulus = Expr.int_z (Z.shift_left Z.one 64) in
  let in_range = Expr.Infix.(i 0 <= o && o < modulus) in
  let p = int_path [ "#o" ] in
  let sp = zero_block ~p a in
  let args = [ s "int32"; a; o ] in
  let no_flag = in_mode bi (fun () -> outcomes sp "mem_load" args) in
  check "no wrap, no flag: the path states no range"
    (List.for_all (fun (_, p) -> not (holds p in_range)) no_flag);
  let os =
    in_mode bi (fun () ->
        with_flag Cuts.no_wrap (fun () -> outcomes sp "mem_load" args))
  in
  check "no wrap, flag: some branch" (not (List.is_empty os));
  List.iter
    (fun (_, p) ->
      check "no wrap, flag: the path states the range" (holds p in_range))
    os;
  let pn = int_path [ "#o" ] ~facts:Expr.Infix.[ o < i 0 ] in
  let spn = zero_block ~p:pn a in
  let neg =
    in_mode bi (fun () ->
        with_flag Cuts.no_wrap (fun () -> outcomes spn "mem_load" args))
  in
  check "no wrap, flag: a surely negative offset gets no range"
    (List.for_all (fun (_, p) -> not (holds p Expr.Infix.(i 0 <= o))) neg);
  let ver_os =
    in_mode ver (fun () ->
        with_flag Cuts.no_wrap (fun () -> outcomes sp "mem_load" args))
  in
  check "no wrap, flag outside bi-abduction: the path states no range"
    (List.for_all (fun (_, p) -> not (holds p in_range)) ver_os)

(* {1 The mode} *)

let () =
  List.iter
    (fun (name, r) ->
      with_flag r (fun () ->
          check
            (name ^ ": refused in verification")
            (Result.is_error (Cuts.check_mode ver));
          check
            (name ^ ": refused in symbolic testing")
            (Result.is_error (Cuts.check_mode Gillian.Utils.Exec_mode.Symbolic));
          check
            (name ^ ": taken in bi-abduction")
            (Result.is_ok (Cuts.check_mode bi))))
    Cuts.flags;
  check "no flag: nothing refused" (Result.is_ok (Cuts.check_mode ver))

let () =
  Fmt.pr "%d passed, %d failed@." !passes !failures;
  if !failures > 0 then exit 1
