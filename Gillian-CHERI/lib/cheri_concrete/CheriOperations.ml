(** The capability as a program holds it, and what a program does with one that
    touches no memory, on literals: the concrete half of the symbolic module of
    this name, where the two forms and the actions are described. *)

module Literal = Gillian.Gil_syntax.Literal
open Cse_concrete.Val
open CapValue

(** {1 The program's form} *)

(** The capability and the pointee's size *)
let of_program : Literal.t -> (cap * Z.t) option = function
  | LList
      [
        Loc b;
        Int o;
        Int base;
        Int length;
        Bool load;
        Bool cap_load;
        Bool store;
        Bool cap_store;
        Bool cap_store_local;
        Bool global;
        Bool tag;
        Int size;
      ] ->
      Some
        ( {
            tag;
            ptr = (b, o);
            base;
            length;
            load;
            cap_load;
            store;
            cap_store;
            cap_store_local;
            global;
          },
          size )
  | _ -> None

let elements ~size (c : cap) : Literal.t list =
  [
    Loc (block c);
    Int (ofs c);
    Int c.base;
    Int c.length;
    Bool c.load;
    Bool c.cap_load;
    Bool c.store;
    Bool c.cap_store;
    Bool c.cap_store_local;
    Bool c.global;
    Bool c.tag;
    Int size;
  ]

let to_program ~size c : Literal.t = LList (elements ~size c)

let null_cap : cap =
  {
    tag = false;
    ptr = (CheriConfig.null_block, Z.zero);
    base = Z.zero;
    length = Z.zero;
    load = false;
    cap_load = false;
    store = false;
    cap_store = false;
    cap_store_local = false;
    global = false;
  }

let null_program = to_program ~size:Z.one null_cap

(** A capability inside a fragment, the one value of a program that keeps the
    memory's form of it: the symbolic half's list ([Cheri_states.CapValue]) *)
let in_fragment (c : cap) : Literal.t =
  LList
    [
      Bool c.tag;
      LList [ Loc (block c); Int (ofs c) ];
      Int c.base;
      Int c.length;
      Bool c.load;
      Bool c.cap_load;
      Bool c.store;
      Bool c.cap_store;
      Bool c.cap_store_local;
      Bool c.global;
    ]

let of_fragment : Literal.t -> t option = function
  | LList
      [
        Int i;
        LList
          [
            Bool tag;
            LList [ Loc b; Int o ];
            Int base;
            Int length;
            Bool load;
            Bool cap_load;
            Bool store;
            Bool cap_store;
            Bool cap_store_local;
            Bool global;
          ];
      ] ->
      Some
        (fragment i
           {
             tag;
             ptr = (b, o);
             base;
             length;
             load;
             cap_load;
             store;
             cap_store;
             cap_store_local;
             global;
           })
  | _ -> None

(** What is neither an address, nor a size, nor stored by any chunk *)
let no_value l = VString (Fmt.to_to_string Literal.pp l)

(** A program's value, as the memory's. A number has its type beside it, so a
    bare integer is no value. *)
let to_memory (l : Literal.t) : t =
  match (of_program l, l) with
  | Some (c, _), _ when equal_capability c null_cap -> VInt Z.zero
  | Some (c, _), _ -> VCap c
  | None, LList [ String ("int" | "long"); Int i ] -> VInt i
  | None, (Undefined | Null) -> VUndef
  | None, _ -> Option.value (of_fragment l) ~default:(no_value l)

(** A program's size: a bare integer *)
let size_to_memory : Literal.t -> t = function
  | Int n -> VInt n
  | l -> no_value l

(** The chunk that a program names: the capability's is ["cap"], whatever its
    width. *)
let chunk_of_program = function
  | "cap" -> Chunk.to_string CheriConfig.cap_chunk
  | ch -> ch

(** The arguments of an action. A chunk is a name in both. *)
let args_to_memory (a : Actions.freeing_action) (args : Literal.t list) =
  match (a, args) with
  | Checked Checked_alloc, [ n ] -> [ size_to_memory n ]
  | Checked Checked_move, [ dst; src; n ] ->
      [ to_memory dst; to_memory src; size_to_memory n ]
  | Checked Checked_store_zeros, [ dst; n ] ->
      [ to_memory dst; size_to_memory n ]
  | Checked Checked_load, [ addr; String ch ] ->
      [ to_memory addr; VString (chunk_of_program ch) ]
  | Checked Checked_store, [ addr; v; String ch ] ->
      [ to_memory addr; to_memory v; VString (chunk_of_program ch) ]
  | _ -> List.map to_memory args

(** The memory's answer to a program, at the capability's chunk and at a byte's,
    where it may be a fragment. No other value is an answer of a load, [alloc]
    or [free]. *)
let of_memory : t -> Literal.t = function
  | VCap c -> to_program ~size:Z.one c
  | VInt i when Z.equal i Z.zero -> null_program
  | VInt i | VNat i -> LList [ String "long"; Int i ]
  | VNull | VUndef -> Undefined
  | v -> (
      match fragment_of v with
      | Some (i, c) -> LList [ Int i; in_fragment c ]
      | None -> Fmt.failwith "CheriOperations: no program's value: %a" pp v)

(** {1 The actions} *)

(** The outputs of [op]: an argument that is no capability, or no number where
    one is due, is refused. NULL's are its twelve elements, as in the symbolic
    half. *)
let execute (op : Actions.operation) (args : Literal.t list) :
    (Literal.t list, string) result =
  let refused = Error "Type" in
  let with_cap l k =
    match of_program l with
    | Some (c, size) -> Ok [ k ~size c ]
    | None -> refused
  in
  let get l f = with_cap l (fun ~size:_ c -> f c) in
  let derive l f = with_cap l (fun ~size c -> to_program ~size (f ~size c)) in
  let with_perm name k =
    match Actions.(named perms) name with
    | Some p -> k p
    | None -> refused
  in
  match (op, args) with
  | Null, [] -> Ok (elements ~size:Z.one null_cap)
  | Cap_width, [] -> Ok [ Literal.Int (Z.of_int CheriConfig.cap_width) ]
  | Get_address, [ l ] ->
      get l (fun c -> Literal.LList [ Loc (block c); Int (ofs c) ])
  | Get_offset, [ l ] -> get l (fun c -> Literal.Int (Z.sub (ofs c) c.base))
  | Get_base, [ l ] -> get l (fun c -> Literal.Int c.base)
  | Get_length, [ l ] -> get l (fun c -> Literal.Int c.length)
  | Get_tag, [ l ] -> get l (fun c -> Literal.Bool c.tag)
  | Get_perm, [ l; String name ] ->
      with_perm name (fun p -> get l (fun c -> Literal.Bool (has_perm c p)))
  | Tag_clear, [ l ] -> derive l (fun ~size:_ -> untag)
  | Perms_clear, [ l; String name ] ->
      with_perm name (fun p -> derive l (fun ~size:_ -> clear_perm p))
  | Address_set, [ l; Int o ] -> derive l (fun ~size:_ -> set_addr o)
  | Bounds_set, [ l; Int n ] -> derive l (fun ~size:_ -> set_bounds n)
  | Add, [ l; Int n ] ->
      derive l (fun ~size c -> set_addr (Z.add (ofs c) (Z.mul n size)) c)
  | Cast, [ l; Int size ] -> with_cap l (fun ~size:_ c -> to_program ~size c)
  | _ -> refused
