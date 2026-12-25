(** The instance's front end. It reads C: a program is given as a [.c] file, and
    the compiler [c2gil] translates it to GIL, which calls the procedures of
    [runtime/*.gil]. The compiler is a program of its own, found on the [PATH];
    the environment variable [C2GIL] names another.

    Under [verify] the specifications come from the annotations in the C file,
    as in Gillian-C3 ({!Gil_logic_gen}). The compiler does not read them: it
    says what the program's types and names are ({!Facts}). *)

module Exec_mode = Gillian.Utils.Exec_mode
module Gillian_result = Gillian.Utils.Gillian_result
module Base = Gillian.Command_line.ParserAndCompiler
module Annot = Gillian.Gil_syntax.Annot.Basic

type init_data = Global_env.t
type tl_ast = unit
type err = unit

let pp_err _ () = ()

module TargetLangOptions = struct
  open Cmdliner

  type t = {
    include_dirs : string list;
    macros : string list;
    warnings : string list;
  }

  let term =
    let docs = Manpage.s_common_options in
    let docv = "DIR" in
    let doc =
      "Add $(docv) to the list of directories used to search for included .h \
       files."
    in
    let include_dirs =
      Arg.(value & opt_all dir [] & info [ "I" ] ~docs ~doc ~docv)
    in
    let docv = "MACRO" in
    let doc =
      "Define $(docv), a name or NAME=VALUE, before the program is read."
    in
    let macros =
      Arg.(value & opt_all string [] & info [ "D" ] ~docs ~doc ~docv)
    in
    let docv = "WARNING" in
    let doc =
      "Pass a warning option on to the compiler, as in -W no-unused-value."
    in
    let warnings =
      Arg.(value & opt_all string [] & info [ "W" ] ~docs ~doc ~docv)
    in
    let options include_dirs macros warnings =
      { include_dirs; macros; warnings }
    in
    Term.(const options $ include_dirs $ macros $ warnings)

  (* The compiler's arguments, in the order of its own help. *)
  let arguments = ref []

  let apply { include_dirs; macros; warnings } =
    let all name = List.concat_map (fun value -> [ name; value ]) in
    arguments := all "-I" include_dirs @ all "-D" macros @ all "-W" warnings
end

let compiler = Option.value (Sys.getenv_opt "C2GIL") ~default:"c2gil"

module Parsing = Gillian.Gil_parsing.Make (Annot)
module Source_files = Gillian.IncrementalAnalysis.SourceFiles

(** The program that the compiler printed to [gil] for the C file [path]. The
    source file on record is [gil], which is new at each run: an incremental run
    analyses the program again, since a header, a macro or the compiler may have
    changed where [path] has not. *)
let parse path ~annotate gil =
  let open Gillian.Utils.Syntaxes.Result in
  let* { labeled_prog; init_data } = Parsing.parse_eprog_from_file gil in
  let* init_data =
    Result.map_error
      (fun msg -> Gillian_result.Error.OperationError msg)
      (Global_env.of_yojson init_data)
  in
  let+ labeled_prog = annotate labeled_prog in
  let source_files = Source_files.make () in
  Source_files.add_source_file source_files ~path:gil;
  Base.
    {
      gil_progs = [ (Filename.chop_extension path ^ ".gil", labeled_prog) ];
      source_files;
      tl_ast = ();
      init_data;
    }

(** Has the run end with a line for each thing that it takes on trust, below the
    engine's "All specs succeeded" and in the same stream: an answer that rests
    on something is not to be read without it. *)
let say_trusted_at_end facts prog =
  let trusted = Gil_logic_gen.taken_on_trust facts prog in
  at_exit (fun () -> List.iter (Fmt.pr "%s@.") (trusted ()))

(** The program with the annotations of the C file [path], by the facts that the
    compiler wrote to [facts] *)
let annotate path facts prog =
  let of_result = function
    | Ok facts -> facts
    | Error msg -> Fmt.failwith "The facts of %s: %s" compiler msg
  in
  match
    let facts = of_result (Facts.of_yojson (Yojson.Safe.from_file facts)) in
    (facts, Gil_logic_gen.(annotate ~path facts (Reader.of_file path) prog))
  with
  | facts, prog ->
      say_trusted_at_end facts prog;
      Ok prog
  | exception Gil_logic_gen.Refused msg ->
      Gillian_result.compilation_error
        (Fmt.str "Refused annotation in %s: %s" path msg)
  | exception Failure msg -> Gillian_result.compilation_error msg

(** The program without the annotations in its functions, for a run that starts
    at main: the predicates that they are about are in none of its states. *)
let leave_out_annotations prog =
  if Gil_logic_gen.drop_annotations prog then
    Fmt.epr
      "The annotations in the functions are left out: they are for verify \
       alone.@.";
  Ok prog

(** Compiles the C file [path] and parses the result. What the compiler says of
    a program that it translates goes to standard error, and what it says of one
    that it does not is the error. *)
let compile path =
  let gil = Filename.temp_file "gillian-cheri" ".gil" in
  let err = Filename.temp_file "gillian-cheri" ".txt" in
  let facts = Filename.temp_file "gillian-cheri" ".json" in
  Fun.protect ~finally:(fun () -> List.iter Sys.remove [ gil; err; facts ])
  @@ fun () ->
  let verifying =
    Exec_mode.is_verification_exec !Gillian.Utils.Config.current_exec_mode
  in
  (* Every function may have a specification, and not only those that main reaches.
     One that is not translated then fails, and the status is 2. *)
  let arguments, annotate =
    if verifying then
      ([ "--all-functions"; "--facts"; facts ], annotate path facts)
    else ([], leave_out_annotations)
  in
  let status =
    Sys.command
      (Filename.quote_command compiler ~stdout:gil ~stderr:err
         (!TargetLangOptions.arguments @ arguments @ [ path ]))
  in
  let messages =
    String.trim (In_channel.with_open_bin err In_channel.input_all)
  in
  match status with
  | (0 | 2) as status when status = 0 || verifying ->
      if messages <> "" then Fmt.epr "%s@." messages;
      parse path ~annotate gil
  | 1 ->
      Gillian_result.compilation_error
        (Fmt.str "%s does not translate %s:\n%s" compiler path messages)
  | 126 | 127 ->
      Gillian_result.operation_error
        (Fmt.str
           "The compiler from C to GIL, %s, cannot be run:\n\
            %s\n\
            Install c2gil on the PATH, or name it in the environment variable \
            C2GIL."
           compiler messages)
  | status ->
      Gillian_result.operation_error
        (Fmt.str "%s failed on %s, with status %d:\n%s" compiler path status
           messages)

let parse_and_compile_files = function
  | [ path ] when Filename.extension path = ".c" -> compile path
  | [ path ] ->
      Gillian_result.operation_error
        (Fmt.str "%s: this instance reads a program in C, a .c file" path)
  | _ -> Gillian_result.operation_error "This instance reads one C file"

let other_imports = []

let default_import_paths =
  Some
    [
      Gillian.Utils.Embedded.dir ~name:"gillian-cheri-runtime"
        (List.map
           (fun f -> (f, Option.get (Runtime_files.read f)))
           Runtime_files.file_list);
    ]

(** Bi-abduction would need a fix for a missing capability, and the layers above
    the memory give none. *)
let initialize : Exec_mode.t -> unit = function
  | BiAbduction ->
      Fmt.epr "gillian-cheri: act is not offered on this memory@.";
      exit 124
  | Verification ->
      Gillian.Utils.Config.delay_entailment := true;
      (* The engine ends a path after this many branches, and [verify] then
         reports the specification as proved. *)
      Gillian.Utils.Config.max_branching := max_int
  | _ -> ()

let fail_message _ ~code:_ _ = None
let pp_expr = Gillian.Gil_syntax.Expr.pp
