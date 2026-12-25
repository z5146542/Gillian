(** The annotations of a C file, as the grammar [Parser] reads them: those in
    its comments, and the text of one in the body of a function *)
module Make (Parser : sig
  exception Error

  val prog :
    (Lexing.lexbuf -> Annot_tokens.token) -> Lexing.lexbuf -> CLogic.CProg.t

  val logic_command_entry :
    (Lexing.lexbuf -> Annot_tokens.token) -> Lexing.lexbuf -> CLogic.CLCmd.t
end) =
struct
  let parse_with_error file token lexbuf =
    try token Annot_lexer.read lexbuf with
    | Annot_lexer.SyntaxError message ->
        Fmt.failwith "SYNTAX ERROR in %s, line %i: %s" file
          lexbuf.Lexing.lex_curr_p.pos_lnum message
    | Parser.Error ->
        let curr = lexbuf.Lexing.lex_curr_p in
        let message =
          Printf.sprintf "unexpected token : %s at loc (%i, %i)"
            (Lexing.lexeme lexbuf) curr.pos_lnum
            (curr.pos_cnum - curr.pos_bol + 1)
        in
        failwith ("PARSER ERROR in " ^ file ^ " : " ^ message)

  let of_file file =
    let inx = open_in file in
    let lexbuf = Lexing.from_channel inx in
    let () = lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = file } in
    let wprog = parse_with_error file Parser.prog lexbuf in
    let () = close_in inx in
    wprog

  (** The step or the invariant [text]. An error gives its place in the text,
      and [place] is where the text stands. *)
  let of_text ~place text =
    parse_with_error place Parser.logic_command_entry (Lexing.from_string text)
end
