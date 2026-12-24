(** The capability as a program holds it, and what a program does with one that
    touches no memory.

    {1 Two forms}

    A compiled program's capability is a list of twelve elements, and the
    memory's one of ten ([CapValue]):

    {v
program  {{ block, offset, base, length,
            load, cap_load, store, cap_store, cap_store_local, global,
            tag, size }}
memory   {{ tag, {{ block, offset }}, base, length,
            load, cap_load, store, cap_store, cap_store_local, global }}
    v}

    [size] is the pointee's, by which [+] scales; it is no part of the
    capability, and one that the memory answers has 1. NULL is the integer 0 in
    the memory, and in a program a capability of a block of its own, with every
    number 0 and every flag off.

    {1 The derivations}

    Each action computes the rule of one operator of the Rocq's expressions
    ([theories/Basics.v]): [Op1CapField], [Op1CapUntag], [Op1CapClearPerm],
    [Op2CapSetAddr], [Op2CapSetBounds]. No GIL text builds a capability but
    [i__global] ([runtime/stdlib_cap256.gil]), a global object's. *)

open Gil_syntax
open Monadic
open CapValue
open CheriActions

(** {1 The program's form} *)

let null_block = Expr.Lit (Loc CheriConfig.null_block)
let size_position = 11

(* The base, the length and the permissions have one position in both forms. *)
let of_program e =
  build (function
    | Tag -> Expr.list_nth e 10
    | Ptr -> EList [ Expr.list_nth e 0; Expr.list_nth e 1 ]
    | (Base | Length | Perm _) as f -> Expr.list_nth e (position f))

let elements ~size c =
  [ block c; ofs c; base c; length c ]
  @ List.map (fun p -> perm p c) perms
  @ [ tag c; size ]

let to_program ~size c = Expr.EList (elements ~size c)

let null_elements =
  elements ~size:Expr.one_i
    (build (function
      | Tag | Perm _ -> Expr.false_
      | Ptr -> EList [ null_block; Expr.zero_i ]
      | Base | Length -> Expr.zero_i))

let null_program = Expr.EList null_elements

let is_null_program c =
  let open Expr.Infix in
  all
    (((fun () -> not (tag c)) :: List.map (fun p () -> not (perm p c)) perms)
    @ [
        (fun () -> length c == Expr.zero_i);
        (fun () -> base c == Expr.zero_i);
        (fun () -> ofs c == Expr.zero_i);
        (fun () -> block c == null_block);
      ])

(** A program's value, as the memory's. A list of any other length, a number's,
    is the same in both. *)
let to_memory v =
  Fast.branch_on
    (all (is_list_of 12 v))
    ~then_:(fun () ->
      let c = of_program v in
      Fast.branch_on (is_null_program c)
        ~then_:(fun () -> Delayed.return null)
        ~else_:(fun () -> Delayed.return c))
    ~else_:(fun () -> Delayed.return v)

(** The memory's answer to a program, at the capability's chunk *)
let of_memory v =
  by_kind
    [
      (is_null v, fun () -> Delayed.return null_program);
      (is_cap v, fun () -> Delayed.return (to_program ~size:Expr.one_i v));
    ]
    ~none:(fun () -> Delayed.return v)

(** The chunk that a program names: the capability's is ["cap"], whatever its
    width. *)
let chunk_of_program : Expr.t -> Expr.t = function
  | Lit (String "cap") -> Expr.string (Chunk.to_string CheriConfig.cap_chunk)
  | ch -> ch

let is_cap_chunk : Expr.t -> bool = function
  | Lit (String s) -> String.equal s (Chunk.to_string CheriConfig.cap_chunk)
  | _ -> false

(** {1 The actions} *)

let perm_named : Expr.t -> perm option = function
  | Lit (String name) -> Actions.(named perms) name
  | _ -> None

(** The outputs of [op]: an argument that is no capability, or no number where
    one is due, is refused. NULL's outputs are its twelve elements, since the
    compiler prints [x := [NULL]()] and uses [x], the list of the outputs, as
    the capability. Every other action has one output. *)
let execute (op : Actions.operation) args =
  let answer v = DR.ok [ v ] in
  let with_cap e k =
    let c = of_program e in
    checks
      [ (all (is_list_of 12 e @ [ (fun () -> is_cap c) ]), "Type") ]
      (fun () -> k c)
  in
  let derive e f =
    let size = Expr.list_nth e size_position in
    with_cap e (fun c -> answer (to_program ~size (f ~size c)))
  in
  let with_int n k = checks [ (has_type n IntType, "Type") ] k in
  match (op, args) with
  | Null, [] -> DR.ok null_elements
  | Cap_width, [] -> answer (Expr.int CheriConfig.cap_width)
  | Get_address, [ e ] -> with_cap e (fun c -> answer (field Ptr c))
  | Get_base, [ e ] -> with_cap e (fun c -> answer (base c))
  | Get_length, [ e ] -> with_cap e (fun c -> answer (length c))
  | Get_tag, [ e ] -> with_cap e (fun c -> answer (tag c))
  | Get_offset, [ e ] ->
      with_cap e (fun c -> answer Expr.Infix.(ofs c - base c))
  | Tag_clear, [ e ] -> derive e (fun ~size:_ -> untag)
  | Address_set, [ e; o ] ->
      with_int o (fun () -> derive e (fun ~size:_ -> set_addr o))
  | Bounds_set, [ e; n ] ->
      with_int n (fun () -> derive e (fun ~size:_ -> set_bounds n))
  | Add, [ e; n ] ->
      with_int n (fun () ->
          derive e (fun ~size c -> set_addr Expr.Infix.(ofs c + (n * size)) c))
  | Cast, [ e; size ] ->
      with_int size (fun () ->
          with_cap e (fun c -> answer (to_program ~size c)))
  | (Get_perm | Perms_clear), [ e; name ] -> (
      match (op, perm_named name) with
      | _, None -> refuse "Type"
      | Get_perm, Some p -> with_cap e (fun c -> answer (perm p c))
      | _, Some p -> derive e (fun ~size:_ -> clear_perm p))
  | _ -> refuse "Type"
