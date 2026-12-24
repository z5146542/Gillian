(** The instance's front end. It reads GIL: a program is given as a [.gil] file,
    with [-a], and may import the runtime ([runtime/*.gil]). *)

module Exec_mode = Gillian.Utils.Exec_mode
module Base = Gillian.Command_line.ParserAndCompiler

module TargetLangOptions = struct
  type t = unit

  let term = Cmdliner.Term.const ()
  let apply () = ()
end

type init_data = Global_env.t
type tl_ast = unit
type err = unit

module Annot = Gillian.Gil_syntax.Annot.Basic

let pp_err _ () = ()

let parse_and_compile_files files =
  Error
    (Gillian.Utils.Gillian_result.Error.OperationError
       (Fmt.str "%a: this instance reads GIL. Give a .gil file, with -a"
          Fmt.(list ~sep:comma string)
          files))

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
  | Verification -> Gillian.Utils.Config.delay_entailment := true
  | _ -> ()

let fail_message _ ~code:_ _ = None
let pp_expr = Gillian.Gil_syntax.Expr.pp
