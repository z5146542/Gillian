(* The contract between the compiler and the runtime, where no compiled program
   shows it. The compiler casts an operand, names the type of a place and names the
   global objects. Each call here leaves that out, as a wrong compiler would, and
   the runtime has to stop the program by name and not answer. Beside it is the call
   as the compiler prints it, which has to pass.

   The programs are GIL, since C has no way to write such a call. They run on both
   halves of the memory. *)

open Both
module Config = Gillian.Utils.Config
module Exec_mode = Gillian.Utils.Exec_mode
module Exec_err = Gillian.General.Exec_err
module G_interpreter = Gillian.General.G_interpreter
module Gillian_result = Gillian.Utils.Gillian_result
module MP = Gillian.Abstraction.MP
module PC = Cheri_gil_lib.ParserAndCompiler
module Parsing = Gillian.Gil_parsing.Make (PC.Annot)
module Conc_state = Gillian.Concrete.State.Make (Cheri_gil_lib.CMemory)

module Conc =
  G_interpreter.Make (Engine.CVal.M) (Engine.CVal.CESubst) (Engine.CStore)
    (Conc_state)
    (PC)
    (External.M)

module Symb_state =
  Engine.SState.Make
    (Gillian.Monadic.MonadicSMemory.Lift (Cheri_gil_lib.MonadicSMemory)) (PC)

module Symb =
  G_interpreter.Make (Engine.SVal.M) (Engine.SVal.SESubst) (Engine.SStore)
    (Symb_state)
    (PC)
    (External.M)

(* {1 Runs} *)

let get = function
  | Ok v -> v
  | Error e -> Fmt.failwith "%a" Gillian_result.Error.pp e

(* A main of the commands [body], after two blocks [p] and [q] of 16 bytes *)
let program body =
  Fmt.str
    {|import "unops_common.gil", "binops_common.gil", "internals.gil",
             "stdlib_cap256.gil", "cheri_purecap_uncompressed.gil";
      proc main() {
        p := "i__malloc"({{ "uint64", 16i }});
        q := "i__malloc"({{ "uint64", 16i }});
        %s
        ret := {{ "int32", 0i }};
        return
      };|}
    body

(* The ending of a path: "ok", or the name of the error *)
let ending pp_err = function
  | Engine.Exec_res.RSucc _ -> "ok"
  | RFail { errors = Exec_err.EFailReached { fail_code; _ } :: _; _ } ->
      fail_code
  | RFail { errors; _ } -> Fmt.str "%a" (Fmt.list pp_err) errors

let endings mode run body =
  Config.current_exec_mode := mode;
  let { Parsing.labeled_prog; _ } =
    get (Parsing.parse_eprog_from_string (program body))
  in
  let prog = get (Parsing.eprog_to_prog ~other_imports:[] labeled_prog) in
  String.concat ", " (run (MP.init_prog prog))

(* [globals] is what the init data names. *)
let concrete =
  endings Exec_mode.Concrete (fun prog ->
      Conc.evaluate_proc (ending Conc.pp_err_t) prog "main" []
        (Conc_state.init String_map.empty))

let symbolic ?(globals = String_map.empty) =
  endings Exec_mode.Symbolic (fun prog ->
      Symb.evaluate_proc (ending Symb.pp_err_t) prog "main" []
        (Symb_state.init globals))

(* {1 The calls} *)

(* The name, the call that breaks the contract with its error, and the call as the
   compiler prints it *)
let calls =
  let fragment =
    {|u := "i__store"(p, p, "cap"); b := "i__load"(p, "uint8");|}
  in
  [
    ( "a char divided, and not promoted",
      {|v := "i__binops_div"({{ "int8", 5i }}, {{ "int8", 2i }});|},
      "operator",
      {|v := "i__binops_div"({{ "int32", 5i }}, {{ "int32", 2i }});|} );
    ( "a byte of a capability compared, and not promoted",
      fragment ^ {|e := "i__binops_cmp_eq"(b, b);|},
      "unsupported",
      fragment ^ {|c := b; u := "i__store"(q, c, "uint8");|} );
    ( "an int stored as a long",
      {|u := "i__store"(p, {{ "int32", 5i }}, "int64");|},
      "type",
      {|u := "i__store"(p, {{ "int64", 5i }}, "int64");|} );
    ( "a byte of a capability stored as an int",
      fragment ^ {|u := "i__store"(q, b, "int32");|},
      "type",
      fragment ^ {|u := "i__store"(q, b, "uint8");|} );
    ( "a pointer stored as an integer",
      {|u := "i__store"(p, q, "uint64");|},
      "type",
      {|u := "i__store"(p, q, "cap");|} );
    ( "an integer stored as a pointer",
      {|u := "i__store"(p, {{ "uint64", 0i }}, "cap");|},
      "type",
      {|n := [NULL](); u := "i__store"(p, n, "cap");|} );
    ( "an address stored as a pointer",
      {|a := "i__cheri_address_get"(q); u := "i__store"(p, a, "cap");|},
      "type",
      {|a := "i__cheri_address_get"(q);
        r := "i__cheri_address_set"(q, a);
        u := "i__store"(p, r, "cap");|}
    );
    ( "an int added to an address, and not converted",
      {|a := "i__cheri_address_get"(q);
        v := "i__binops_add"(a, {{ "int32", 1i }});|},
      "operator",
      {|a := "i__cheri_address_get"(q);
        v := "i__binops_add"(a, {{ "uint64", 1i }});|}
    );
    ( "the difference of a signed and an unsigned address",
      {|a := "i__cheri_address_get"(q); b := "i__unops_cast"("int64", a);
        v := "i__binops_sub"(a, b);|},
      "operator",
      {|a := "i__cheri_address_get"(q); v := "i__binops_sub"(a, a);|} );
    ( "an undefined value stored without the type",
      {|x := undefined; u := "i__store"(p, x);|},
      "type",
      {|x := undefined; u := "i__store"(p, x, "int32");|} );
  ]

(* A global object. If the init data does not name it, the symbolic stack for the
   program has no permission level to lower; the concrete one always has it. *)
let global =
  {|n := "i__global_make"($loc_n, {{ "uint64", 4i }});
    u := "i__global_finish"($loc_n);|}

let () =
  Config.set_runtime_paths ?default_folders:PC.default_import_paths [];
  let ends name want got =
    check (Fmt.str "%s: %s, and not %s" name want got) (String.equal want got)
  in
  List.iter
    (fun (name, broken, error, printed) ->
      List.iter
        (fun (half, run) ->
          ends (name ^ half) error (run broken);
          ends (name ^ half ^ ", as the compiler prints it") "ok" (run printed))
        [ (", concrete", concrete); (", symbolic", fun text -> symbolic text) ])
    calls;
  let got = symbolic global in
  check
    (Fmt.str "a global that the init data does not name: %s" got)
    (mentions got "the init data names none");
  let globals = String_map.singleton "$loc_n" (Global_env.GlobVar "n") in
  ends "a global that the init data names" "ok" (symbolic ~globals global)

let () = finish "contract"
