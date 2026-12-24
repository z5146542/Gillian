(** Capabilities as GIL lists ([CapValue.v]).

    The Rocq's value has a constructor for a capability. GIL has none, so in
    this memory a capability is the list of its ten fields, in the order of
    [capability]'s ([theories/Basics.v]), and "is a capability" ([sis_cap]) asks
    for the length and the type of each field:

    {v
{{ tag, {{ block, offset }}, base, length,
   load, cap_load, store, cap_store, cap_store_local, global }}
    v} *)

open Gil_syntax

type perm = Actions.perm =
  | CPLoad
  | CPCapLoad
  | CPStore
  | CPCapStore
  | CPCapStoreLocal
  | CPGlobal

let perms = List.map snd Actions.perms

(** [cap_field] *)
type field = Tag | Ptr | Base | Length | Perm of perm

let position = function
  | Tag -> 0
  | Ptr -> 1
  | Base -> 2
  | Length -> 3
  | Perm CPLoad -> 4
  | Perm CPCapLoad -> 5
  | Perm CPStore -> 6
  | Perm CPCapStore -> 7
  | Perm CPCapStoreLocal -> 8
  | Perm CPGlobal -> 9

let fields = [ Tag; Ptr; Base; Length ] @ List.map (fun p -> Perm p) perms

(** [cap_field_type] *)
let field_type : field -> Type.t = function
  | Tag | Perm _ -> BooleanType
  | Ptr -> ListType
  | Base | Length -> IntType

(** [scap_field] *)
let field f c = Expr.list_nth c (position f)

let tag = field Tag
let perm p = field (Perm p)
let block c = Expr.list_nth (field Ptr c) 0

(** [scap_cur] *)
let ofs c = Expr.list_nth (field Ptr c) 1

let base = field Base
let length = field Length

(** The capability whose field [f] is [value f] *)
let build value = Expr.EList (List.map value fields)

(** [c] with the fields that [value] gives *)
let update c value =
  build (fun f -> Option.value (value f) ~default:(field f c))

(* A question that the form of the expression answers takes no solver. *)
let has_type (e : Expr.t) ty =
  match e with
  | Lit l -> Expr.bool (Type.equal (Literal.type_of l) ty)
  | EList _ -> Expr.bool (Type.equal ListType ty)
  | ALoc _ -> Expr.bool (Type.equal ObjectType ty)
  | _ -> Expr.type_eq e ty

let has_length (e : Expr.t) n =
  match e with
  | EList _ | Lit _ -> (
      match Expr.list_length e with
      | Lit (Int k) -> Expr.bool (Z.equal k (Z.of_int n))
      | _ -> Expr.false_)
  | _ -> Expr.Infix.(Expr.list_length e == Expr.int n)

(** The conjunction of [tests], with no test asked after one whose form is
    false: a list too short has no field to ask for. *)
let all tests =
  let rec go acc = function
    | [] -> Expr.conjunct (List.rev acc)
    | test :: tests -> (
        match test () with
        | Expr.Lit (Bool false) -> Expr.false_
        | Lit (Bool true) -> go acc tests
        | e -> go (e :: acc) tests)
  in
  go [] tests

let is_list_of n e =
  [ (fun () -> has_type e ListType); (fun () -> has_length e n) ]

(** [sis_cap] *)
let is_cap e =
  all
    (is_list_of 10 e
    @ List.map (fun f () -> has_type (field f e) (field_type f)) fields
    @ [
        (fun () -> has_length (field Ptr e) 2);
        (fun () -> has_type (block e) ObjectType);
        (fun () -> has_type (ofs e) IntType);
      ])

(** [sfragment]: the byte [i] of [c], as a value *)
let fragment i c = Expr.EList [ i; c ]

(** [sfragment_index] *)
let index f = Expr.list_nth f 0

(** [sfragment_cap] *)
let fragment_cap f = Expr.list_nth f 1

(** [sis_fragment] *)
let is_fragment e =
  all
    (is_list_of 2 e
    @ [
        (fun () -> has_type (index e) IntType);
        (fun () -> is_cap (fragment_cap e));
      ])

(** [scap_tagged_local]: such a capability may be stored only through one that
    has [CPCapStoreLocal] *)
let tagged_local c = Expr.Infix.(tag c && not (perm CPGlobal c))

(** {1 The derivations}

    [theories/Basics.v] [cap_untag] to [cap_set_bounds]: the values of the
    operators [Op1CapUntag], [Op1CapClearPerm], [Op2CapSetAddr] and
    [Op2CapSetBounds]. *)

let untag c =
  update c (function
    | Tag -> Some Expr.false_
    | _ -> None)

(** [sfragment_untag] ([CheriTags.v]) *)
let fragment_untag f = fragment (index f) (untag (fragment_cap f))

let clear_perm p c =
  update c (function
    | Perm q when p = q -> Some Expr.false_
    | _ -> None)

(** The tag stays, inside the bounds or not. *)
let set_addr o c =
  update c (function
    | Ptr -> Some (EList [ block c; o ])
    | _ -> None)

(** The bounds become the [n] bytes from the cursor. Outside the old bounds, or
    with a negative length, the tag is cleared. *)
let set_bounds n c =
  let open Expr.Infix in
  let inside =
    Expr.zero_i <= n && base c <= ofs c && ofs c + n <= base c + length c
  in
  update c (function
    | Tag -> Some (tag c && inside)
    | Base -> Some (ofs c)
    | Length -> Some n
    | _ -> None)
