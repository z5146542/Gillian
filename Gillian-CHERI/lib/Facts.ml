(** What the compiler says of a C program beside its GIL ([c2gil --facts]): the
    layouts, types and names that a specification needs. *)

type ty =
  | Integer of string
      (** by the name of the runtime's [i__chunk], or ["_Bool"] *)
  | Void
  | Pointer of ty
  | Struct of string
  | Union of string
  | Array of ty * int
  | Other of string  (** what has no translation, in the compiler's words *)

let rec ty_of_yojson : Yojson.Safe.t -> (ty, string) result =
  let ( let+ ) r f = Result.map f r in
  function
  | `String "void" -> Ok Void
  | `String name -> Ok (Integer name)
  | `Assoc [ ("pointer", ty) ] ->
      let+ ty = ty_of_yojson ty in
      Pointer ty
  | `Assoc [ ("array", ty); ("length", `Int n) ] ->
      let+ ty = ty_of_yojson ty in
      Array (ty, n)
  | `Assoc [ ("struct", `String tag) ] -> Ok (Struct tag)
  | `Assoc [ ("union", `String tag) ] -> Ok (Union tag)
  | `Assoc [ ("other", `String what) ] -> Ok (Other what)
  | json -> Error ("Facts.ty: " ^ Yojson.Safe.to_string json)

let rec pp_ty fmt = function
  | Integer name -> Fmt.string fmt name
  | Void -> Fmt.string fmt "void"
  | Pointer ty -> Fmt.pf fmt "a pointer to %a" pp_ty ty
  | Struct tag -> Fmt.pf fmt "struct %s" tag
  | Union tag -> Fmt.pf fmt "union %s" tag
  | Array (ty, n) -> Fmt.pf fmt "an array of %d %a" n pp_ty ty
  | Other what -> Fmt.string fmt what

type field = {
  name : string;
  offset : int; [@default 0]
  bit_field : bool; [@default false]
  ty : ty; [@key "type"]
}
[@@deriving of_yojson { strict = false }]

type structure = {
  name : string;
  kind : string;  (** ["struct"] or ["union"] *)
  size : int; [@default 0]
  align : int; [@default 1]
  refused : bool; [@default false]
  fields : field list; [@default []]
}
[@@deriving of_yojson { strict = false }]

(** [variable] holds the argument when the procedure starts. *)
type parameter = {
  name : string;
  variable : string; [@default ""]
  ty : ty; [@key "type"]
}
[@@deriving of_yojson { strict = false }]

(** A variable of a function that an annotation in its body can name, by its
    name in GIL. One in memory has the type of the object there. *)
type variable = { variable : string; ty : ty [@key "type"] }
[@@deriving of_yojson { strict = false }]

(** One that is only [declared] has no procedure, and its parameters have no
    names. One that is [refused] has a procedure that only fails. *)
type func = {
  name : string;
  procedure : string;
  refused : bool;
  declared : bool; [@default false]
  parameters : parameter list;
  variables : variable list; [@default []]
  result : ty;
}
[@@deriving of_yojson { strict = false }]

type global = {
  name : string;
  location : string;
  ty : ty; [@key "type"]
  size : int;
  static_in : string option; [@key "in"] [@default None]
      (** the function that declares it, for a static variable of one *)
}
[@@deriving of_yojson { strict = false }]

type literal = { location : string } [@@deriving of_yojson { strict = false }]

type t = {
  structures : structure list;
  functions : func list;
  globals : global list;
  strings : literal list;
}
[@@deriving of_yojson { strict = false }]
