(** The GIL of the annotations in a C file: Gillian-C3's [gil_logic_gen.ml], for
    capabilities.

    {1 The values}

    In a specification a C value has one form. A pointer is the memory's, a
    capability or [{{ "int", 0 }}] for NULL. An integer is [{{ "int", n }}] with
    [n] its value in C, so [int(5)] and [long(5)] are one value. A program holds
    both in another form, which has a type. So a parameter and [ret] stand for
    their values by the predicates [i__pointer] and [i__integer_of], with the
    type that the compiler gives ({!Facts}).

    {1 The points-to}

    [p -> T] says that [p] has enough rights for a [T]: the tag, bounds that
    contain it, the permissions to load and to store, for a [T] with a pointer
    in it those of capabilities too. [p -m> T] says that [p] is what [malloc]
    gives for a [T]. The predicates are in [runtime/logic_cap.gil]. *)

open Gil_syntax
open Cse_annotations.CLogic

(** An annotation that has no GIL, with the reason *)
exception Refused of string

let refuse fmt = Fmt.kstr (fun reason -> raise (Refused reason)) fmt

(** NULL, in the grammar's syntax, which has no word for a capability. It is a
    mark and no value: a pointer written by its fields is refused, but for this
    one, and [ptr(0, 0)] in an annotation reads as NULL. *)
let null_mark = CSVal.Sptr (Int Z.zero, Int Z.zero)

module Annot_parser = Cse_annotations.Annot_parser.Make (struct
  let null = null_mark
end)

module SS = Gillian.Utils.Containers.SS
module Reader = Cse_annotations.Annot_reader.Make (Annot_parser)

(** What a name in an annotation stands for: a value, of a C type if it is the
    program's, and then [related] to the variable of the program *)
type name = { value : Expr.t; ty : Facts.ty option; related : Asrt.t }

type env = {
  facts : Facts.t;
  place : string;  (** what the annotation is about, for a message *)
  names : (string * (unit -> name)) list;
      (** One that has no value here refuses the annotation, by the reason. *)
  mentioned : (string, Asrt.t) Hashtbl.t;
      (** the names met so far, each with what relates it to the program *)
  logical : (string * Facts.ty) list;
      (** the C types that the annotation shows of its logical variables
          ({!learn}) *)
  given : string list;
      (** the logical variables that have a value on every way to a step in a
          body *)
  named : (string * string) list;
      (** those that have one on some way to a step, each with what gives it.
          The step may not bind them ({!check_bound}). *)
  own_preds : (string, Pred.t) Hashtbl.t;
      (** the predicates of the structures and the invariants met so far *)
}

let refuse_in env fmt = Fmt.kstr (fun m -> refuse "%s: %s" env.place m) fmt

(** What the generator's own logical variables begin with *)
let own_lvar = "#i__"

let fresh_lvar =
  let count = ref 0 in
  fun () ->
    incr count;
    Expr.LVar (Fmt.str "%s%d" own_lvar !count)

(** {1 Integers} *)

type integer = { size : int; signed : bool }

let integer env = function
  | "int8" -> { size = 1; signed = true }
  | "uint8" -> { size = 1; signed = false }
  | "int16" -> { size = 2; signed = true }
  | "uint16" -> { size = 2; signed = false }
  | "int32" -> { size = 4; signed = true }
  | "uint32" -> { size = 4; signed = false }
  | "int64" -> { size = 8; signed = true }
  | "uint64" -> { size = 8; signed = false }
  | name -> refuse_in env "%s is no integer type" name

let pow2 = Z.shift_left Z.one

let range { size; signed } =
  let bits = 8 * size in
  if signed then (Z.neg (pow2 (bits - 1)), Z.pred (pow2 (bits - 1)))
  else (Z.zero, Z.pred (pow2 bits))

(** The memory has one chunk at 4 and at 8 bytes, the signed one ([i__chunk] in
    [runtime/internals.gil]). *)
let chunk { size; signed } =
  match (size, signed) with
  | 1, true -> Chunk.Mint8signed
  | 1, false -> Mint8unsigned
  | 2, true -> Mint16signed
  | 2, false -> Mint16unsigned
  | 4, _ -> Mint32
  | _ -> Mint64

let int_value n = Expr.EList [ Expr.string "int"; n ]
let null_value = int_value Expr.zero_i

(** {1 The types of the program} *)

let structure env tag =
  match
    List.find_opt
      (fun (s : Facts.structure) -> s.name = tag && s.kind = "struct")
      env.facts.structures
  with
  | None -> refuse_in env "the program has no struct %s" tag
  | Some { refused = true; _ } ->
      refuse_in env
        "struct %s has another layout in the compiler, or a function declares \
         one of the same name"
        tag
  | Some s -> s

let rec size_of env : Facts.ty -> int = function
  | Integer "_Bool" -> 1
  | Integer name -> (integer env name).size
  | Pointer _ -> Chunk.size CheriConfig.cap_chunk
  | Struct tag -> (structure env tag).size
  | Array (ty, n) -> n * size_of env ty
  | (Void | Union _ | Other _) as ty ->
      refuse_in env "%a is not covered" Facts.pp_ty ty

(** Whether a pointer is among the bytes of a value *)
let rec has_pointer env : Facts.ty -> bool = function
  | Pointer _ -> true
  | Array (ty, _) -> has_pointer env ty
  | Struct tag ->
      List.exists
        (fun (f : Facts.field) -> has_pointer env f.ty)
        (structure env tag).fields
  | Integer _ | Void | Union _ | Other _ -> false

(** {1 The memory} *)

let ( ++ ) = Expr.Infix.( + )
let pred name args = Asrt.pred name args []
let core name ins outs = Asrt.CorePred (name, ins, outs)
let chunk_expr ch = Expr.string (Chunk.to_string ch)

(** A cell's chunk, and the memory's word for a number there *)
let cell_chunk (ch : Chunk.t) =
  [ chunk_expr ch; Expr.string (if ch = Mint64 then "long" else "int") ]

(** An array's content is a list of numbers, those of the memory. An unsigned
    element of 4 or 8 bytes would be there as another number, and NULL as 0. *)
let array_chunk env (ty : Facts.ty) =
  match ty with
  | Integer "_Bool" -> Chunk.Mint8unsigned
  | Integer name ->
      let i = integer env name in
      if i.size >= 4 && not i.signed then
        refuse_in env
          "an array of %s is not covered: the memory's number for an element \
           may be another than C's"
          name;
      chunk i
  | ty -> refuse_in env "an array of %a is not covered" Facts.pp_ty ty

let struct_pred tag = "i__struct_" ^ tag

(** What a cell of the integer type [name] is: which of the runtime's predicates
    on cells is its own, by the end of its name, and the arguments that say its
    chunk and its range *)
let integer_cell env name =
  let cell ch (low, high) more =
    cell_chunk ch @ List.map Expr.int_z (low :: high :: more)
  in
  match name with
  | "_Bool" -> ("", cell Mint8unsigned (Z.zero, Z.one) [])
  | _ ->
      let i = integer env name in
      if i.size >= 4 && not i.signed then
        let least, _ = range { i with signed = true } and _, high = range i in
        ("_unsigned", cell (chunk i) (least, high) [ Z.succ high ])
      else ("", cell (chunk i) (range i) [])

(** The cell or the cells of a [ty] at the offset [ofs] of the block [loc], and
    their value [v] *)
let rec cells env ~loc ~ofs (ty : Facts.ty) v =
  match ty with
  | Integer name ->
      let kind, args = integer_cell env name in
      [ pred ("i__cell" ^ kind) ((loc :: ofs :: args) @ [ v ]) ]
  | Pointer _ -> [ pred "i__cell_pointer" [ loc; ofs; v ] ]
  | Struct tag ->
      let values =
        List.map (fun _ -> fresh_lvar ()) (structure env tag).fields
      in
      Asrt.Pure Expr.Infix.(v == EList values)
      :: struct_cells env ~loc ~ofs tag values
  | Array (element, n) ->
      let ch = chunk_expr (array_chunk env element) in
      [ core "array" [ loc; ofs; Expr.int n; ch ] [ v ] ]
  | (Void | Union _ | Other _) as ty ->
      refuse_in env "%a is not covered" Facts.pp_ty ty

and struct_cells env ~loc ~ofs tag values =
  let s = structure env tag in
  let given, due = (List.length values, List.length s.fields) in
  if given <> due then
    refuse_in env "struct %s has %d fields, and %d are given" tag due given;
  if not (Hashtbl.mem env.own_preds tag) then
    Hashtbl.replace env.own_preds tag (pred_of_struct env s);
  [ pred (struct_pred tag) (loc :: ofs :: values) ]

(** The predicate of a structure: a cell for each field, and a hole for each
    padding, so that it covers every byte *)
and pred_of_struct env (s : Facts.structure) =
  let env = { env with place = "struct " ^ s.name } in
  let loc = Expr.PVar "loc" and ofs = Expr.PVar "ofs" in
  let at n = ofs ++ Expr.int n in
  let hole low high =
    if low < high then [ core "hole" [ loc; at low; at high ] [] ] else []
  in
  let field (last, asrts) (f : Facts.field) =
    if f.bit_field then refuse_in env "the bit-field %s is not covered" f.name;
    if f.name = "" then refuse_in env "a field without a name is not covered";
    let value = Expr.PVar ("f_" ^ f.name) in
    ( f.offset + size_of env f.ty,
      cells env ~loc ~ofs:(at f.offset) f.ty value @ hole last f.offset @ asrts
    )
  in
  let last, asrts = List.fold_left field (0, []) s.fields in
  let params =
    ("loc", Some Type.ObjectType)
    :: ("ofs", Some Type.IntType)
    :: List.map
         (fun (f : Facts.field) -> ("f_" ^ f.name, Some Type.ListType))
         s.fields
  in
  Pred.
    {
      pred_name = struct_pred s.name;
      pred_source_path = None;
      pred_loc = None;
      pred_internal = true;
      pred_num_params = List.length params;
      pred_params = params;
      ins_number = 2;
      pred_definitions = [ (None, hole last s.size @ asrts) ];
      pred_facts = [];
      pred_guard = None;
      pred_pure = false;
      pred_abstract = false;
      pred_nounfold = false;
    }

(** {1 Expressions and formulas}

    Each gives, beside its GIL, the types that the words [int] and [long] state
    of a number. *)

let types t (e : Expr.t) =
  match e with
  | PVar _ | LVar _ -> [ Asrt.Types [ (e, t) ] ]
  | _ -> []

let trans_binop : CBinOp.t -> BinOp.t = function
  | LstCons | LstCat | PtrPlus -> invalid_arg "trans_binop"
  | Plus -> IPlus
  | Times -> ITimes
  | Minus -> IMinus
  | Div -> IDiv
  | Equal -> Equal
  | SetSub -> SetSub
  | SetDiff -> SetDiff
  | SetMem -> SetMem
  | LessThan -> ILessThan
  | And -> And
  | Or -> Or

let find_name env x =
  Option.map
    (fun name ->
      let name = name () in
      Hashtbl.replace env.mentioned x name.related;
      name)
    (List.assoc_opt x env.names)

let trans_simpl_expr env : CSimplExpr.t -> Expr.t = function
  | PVar x -> (
      match find_name env x with
      | Some { value; _ } -> value
      | None -> refuse_in env "%s has no meaning here" x)
  | LVar x -> LVar x
  | Loc l -> Lit (Loc l)
  | Int i -> Lit (Int i)
  | Bool b -> Lit (Bool b)
  | String s -> Lit (String s)

let trans_sval env (v : CSVal.t) =
  match v with
  | v when v = null_mark -> ([], null_value)
  | Sint e | Slong e ->
      let e = trans_simpl_expr env e in
      (types IntType e, int_value e)
  | Sfloat _ | Ssingle _ ->
      refuse_in env "%a: this instance has no floating-point numbers" CSVal.pp v
  | Sptr _ ->
      refuse_in env "%a: a pointer is not written by its fields" CSVal.pp v
  | Sfunptr _ ->
      refuse_in env "%a: a pointer to a function is not covered" CSVal.pp v

let rec trans_expr env (e : CExpr.t) : Asrt.t * Expr.t =
  match e with
  | SExpr e -> ([], trans_simpl_expr env e)
  | SVal v -> trans_sval env v
  | EList es ->
      let a, es = trans_exprs env es in
      (a, EList es)
  | ESet es ->
      let a, es = trans_exprs env es in
      (a, ESet es)
  | BinOp (e1, op, e2) -> (
      let a1, e1 = trans_expr env e1 in
      let a2, e2 = trans_expr env e2 in
      let a = a1 @ a2 in
      match op with
      | LstCat -> (a, Expr.list_cat e1 e2)
      | LstCons -> (a, Expr.list_cat (EList [ e1 ]) e2)
      | PtrPlus ->
          let moved = fresh_lvar () in
          (a @ [ pred "i__moved" [ e1; e2; moved ] ], moved)
      | op -> (a, BinOp (e1, trans_binop op, e2)))
  | UnOp (op, e) ->
      let a, e = trans_expr env e in
      let op : UnOp.t =
        match op with
        | LstLen -> LstLen
        | Not -> Not
      in
      (a, UnOp (op, e))
  | NOp (SetUnion, es) ->
      let a, es = trans_exprs env es in
      (a, NOp (SetUnion, es))
  | LstSub (lst, start, len) ->
      let a1, lst = trans_expr env lst in
      let a2, start = trans_expr env start in
      let a3, size = trans_expr env len in
      (a1 @ a2 @ a3, Expr.list_sub ~lst ~start ~size)

and trans_exprs env es =
  let asrts, es = List.split (List.map (trans_expr env) es) in
  (List.concat asrts, es)

(** The C type of an expression, if it is a variable that has one *)
let type_of env : CExpr.t -> Facts.ty option = function
  | SExpr (PVar x) -> Option.bind (find_name env x) (fun { ty; _ } -> ty)
  | SExpr (LVar x) -> List.assoc_opt x env.logical
  | _ -> None

let refuse_written_pointer env (e1 : CExpr.t) (e2 : CExpr.t) =
  match (type_of env e1, e1, e2) with
  | Some (Pointer _), SExpr e, EList _ ->
      refuse_in env "%a is a pointer, and is not written by its fields"
        CSimplExpr.pp e
  | _ -> ()

let rec trans_form env (f : CFormula.t) : Asrt.t * Expr.t =
  let exprs e1 op e2 =
    let a1, e1 = trans_expr env e1 in
    let a2, e2 = trans_expr env e2 in
    (a1 @ a2, op e1 e2)
  in
  let forms f1 op f2 =
    let a1, f1 = trans_form env f1 in
    let a2, f2 = trans_form env f2 in
    (a1 @ a2, op f1 f2)
  in
  let open Expr.Infix in
  match f with
  | True -> ([], Expr.true_)
  | False -> ([], Expr.false_)
  | Eq (e1, e2) ->
      refuse_written_pointer env e1 e2;
      refuse_written_pointer env e2 e1;
      exprs e1 ( == ) e2
  | LessEq (e1, e2) -> exprs e1 ( <= ) e2
  | Less (e1, e2) -> exprs e1 ( < ) e2
  | SetMem (e1, e2) -> exprs e1 (fun e1 e2 -> Expr.BinOp (e1, SetMem, e2)) e2
  | Or (f1, f2) -> forms f1 ( || ) f2
  | And (f1, f2) -> forms f1 ( && ) f2
  | Implies (f1, f2) -> forms f1 ( ==> ) f2
  | Not f ->
      let a, f = trans_form env f in
      (a, not f)
  | ForAll (xs, f) ->
      let a, f = trans_form env f in
      (a, Expr.ForAll (xs, f))
  | IntsIn _ ->
      refuse_in env
        "ints_in(..) stands beside the ARRAY that it is about, and not inside \
         a formula"

(** {1 Assertions} *)

(** The type of the cell that [p -> c] or [p -g> c] is about: [ty], what [p]
    points to if that is an integer, or what the words of [c] name *)
let cell_type env ptr (ty : Facts.ty option) (c : CConstructor.t) : Facts.ty =
  let named : Facts.ty =
    match c with
    | ConsStruct (tag, _) -> Struct tag
    | ConsExpr (SVal (Sint _)) -> Integer "int32"
    | ConsExpr (SVal (Slong _)) -> Integer "int64"
    | ConsExpr _ -> Pointer Void
  in
  match (ty, c) with
  | Some (Integer _ as ty), ConsExpr (SVal (Sint _ | Slong _)) ->
      let size, due = (size_of env named, size_of env ty) in
      if size <> due then
        refuse_in env
          "%a names a cell of %d bytes, and that of %a is %a, of %d; its value \
           can be a variable, with an equation beside it"
          CConstructor.pp c size CExpr.pp ptr Facts.pp_ty ty due;
      ty
  | Some (Integer _ as ty), ConsExpr _ -> ty
  | _ -> named

let pointed env ptr c =
  let ty =
    match type_of env ptr with
    | Some (Pointer ty) -> Some ty
    | _ -> None
  in
  cell_type env ptr ty c

(** The cells of [p -> c] at an offset of a block *)
let constructor_cells env ~loc ~ofs ty (c : CConstructor.t) =
  match c with
  | ConsStruct (tag, es) ->
      let a, es = trans_exprs env es in
      a @ struct_cells env ~loc ~ofs tag es
  | ConsExpr e ->
      let a, e = trans_expr env e in
      a @ cells env ~loc ~ofs ty e

let global env name =
  let named (g : Facts.global) = g.name = name in
  let globals = List.filter named env.facts.globals in
  match globals with
  | [ g ] -> g
  | [] -> refuse_in env "the program has no global %s that a function uses" name
  | _ -> refuse_in env "%s names more than one variable" name

(** The permission level of a global object, a constant one too ([i__global] in
    [runtime/stdlib_cap256.gil]) *)
let global_level = Expr.int 2

let trans_points_to env (typ : CAssert.points_to_type) ptr c =
  match (typ, ptr) with
  | Global, CExpr.SExpr (String name) ->
      let g = global env name in
      let loc = Expr.Lit (Loc g.location) in
      let same =
        match (cell_type env ptr (Some g.ty) c, g.ty) with
        | Pointer _, Pointer _ -> true
        | ty, ty' -> ty = ty'
      in
      if not same then refuse_in env "%s is %a" name Facts.pp_ty g.ty;
      core "bounds" [ loc ] [ Expr.int g.size ]
      :: core "perm" [ loc ] [ global_level ]
      :: constructor_cells env ~loc ~ofs:Expr.zero_i g.ty c
  | Global, _ -> invalid_arg "trans_points_to: a global without a name"
  | (Normal | Malloced), _ ->
      let ty = pointed env ptr c in
      let size = Expr.int (size_of env ty) in
      let a, m = trans_expr env ptr in
      let loc = fresh_lvar () in
      let rights, ofs =
        if typ = Malloced then (pred "i__malloced" [ m; loc; size ], Expr.zero_i)
        else
          let ofs = fresh_lvar () in
          let name =
            if has_pointer env ty then "i__rights_cap" else "i__rights"
          in
          (pred name [ m; size; loc; ofs ], ofs)
      in
      a @ (rights :: constructor_cells env ~loc ~ofs ty c)

(** A permission level, by CompCert's name for it or as a number *)
let trans_level env : CExpr.t -> Asrt.t * Expr.t = function
  | SExpr (PVar "Nonempty") -> ([], Expr.int 0)
  | SExpr (PVar "Readable") -> ([], Expr.int 1)
  | SExpr (PVar "Writable") -> ([], Expr.int 2)
  | SExpr (PVar "Freeable") -> ([], Expr.int 3)
  | e -> trans_expr env e

let rec conjuncts : CAssert.t -> CAssert.t list = function
  | Star (a1, a2) -> conjuncts a1 @ conjuncts a2
  | a -> [ a ]

(** [env] with the C types that [asrt] shows of its logical variables: [#x] in
    [x == #x] has the type of [x], one in the place of a field or of a cell has
    that of the field or of the cell. So [#p -> int(#n)] in an [ensures] is the
    cell that [p -> int(#n)] is in the [requires]. *)
let learn env asrt =
  let conjs = conjuncts asrt in
  let equal env (x : CExpr.t) ty =
    match (x, ty) with
    | SExpr (LVar x), Some ty when not (List.mem_assoc x env.logical) ->
        { env with logical = (x, ty) :: env.logical }
    | _ -> env
  in
  let about env : CAssert.t -> env = function
    | Pure (Eq (e1, e2)) ->
        let env = equal env e1 (type_of env e2) in
        equal env e2 (type_of env e1)
    | PointsTo { constr = ConsStruct (tag, es); _ } ->
        let fields = (structure env tag).fields in
        if List.compare_lengths fields es = 0 then
          List.fold_left2
            (fun env (f : Facts.field) e -> equal env e (Some f.ty))
            env fields es
        else env
    | PointsTo { ptr; constr = ConsExpr e; _ } -> (
        match type_of env ptr with
        | Some (Pointer ty) -> equal env e (Some ty)
        | _ -> env)
    | _ -> env
  in
  let rec go env =
    let env' = List.fold_left about env conjs in
    if List.compare_lengths env'.logical env.logical = 0 then env else go env'
  in
  go env

(** The type of an array's elements: what the pointer points to, if it is the
    program's, or what the word names. [char] is unsigned, as the compiler has
    it. *)
let element env ptr (word : Chunk.t) : Facts.ty =
  let named : Facts.ty =
    match word with
    | Mint8unsigned -> Integer "uint8"
    | Mint16unsigned -> Integer "uint16"
    | Mint32 -> Integer "int32"
    | Mint64 -> Integer "int64"
    | ch when ch = Chunk.ptr -> Pointer Void
    | _ -> refuse_in env "this instance has no floating-point numbers"
  in
  match type_of env ptr with
  | Some (Pointer ((Integer _ | Pointer _) as ty))
    when size_of env ty = size_of env named -> ty
  | _ -> named

(** Refuses the value of a part that is written at another type than [ty], or as
    a number that a [ty] does not hold: no memory has such a part, and the
    specification would have no case. *)
let check_part_value env asrt (ty : Facts.ty) (value : CExpr.t) =
  let other () =
    refuse_in env "%a: the value is not one of the type named" CAssert.pp asrt
  in
  let number name sizes (n : CSimplExpr.t) =
    if not (List.mem (size_of env ty) sizes) then other ();
    let low, high =
      if name = "_Bool" then (Z.zero, Z.one) else range (integer env name)
    in
    match n with
    | Int n when Z.lt n low || Z.gt n high ->
        refuse_in env "%a: the value is not in the range of the type named"
          CAssert.pp asrt
    | _ -> ()
  in
  match (ty, value) with
  | Integer _, SVal v when v = null_mark -> other ()
  | Integer name, SVal (Sint n) -> number name [ 1; 2; 4 ] n
  | Integer name, SVal (Slong n) -> number name [ 8 ] n
  | Pointer _, SVal (Sint _ | Slong _) -> other ()
  | _, SExpr (Int _ | Bool _ | String _ | Loc _) -> other ()
  | _ -> ()

(** The facts [ints_in(l, lo, hi)] of a star whose list is an array's content
    and whose range is the element's: such an array has only integers in it
    ([i__array_defined]). *)
let about_array env conjs (l : CExpr.t) lo hi =
  List.exists
    (function
      | CAssert.Array { ptr; chunk; content; _ } when content = l -> (
          match element env ptr chunk with
          | Integer "_Bool" -> false
          | Integer name ->
              let low, high = range (integer env name) in
              Z.equal low lo && Z.equal high hi
          | _ -> false)
      | _ -> false)
    conjs

let rec trans_asrt env asrt : Asrt.t =
  let env = learn env asrt in
  let conjs = conjuncts asrt in
  match List.concat_map (trans_atom env conjs) conjs with
  | [] -> [ Asrt.Emp ]
  | a -> a

and trans_atom env conjs (a : CAssert.t) : Asrt.t =
  match a with
  | Star _ -> trans_asrt env a
  | Emp -> []
  | Pure (IntsIn (l, SExpr (Int lo), SExpr (Int hi)))
    when about_array env conjs l lo hi -> []
  | Pure (IntsIn (l, lo, hi)) ->
      (* a fact that does not pair, such as one on an array in a structure: the
         memory's set of defined lists ([Stacks.Defined]) *)
      let a, args = trans_exprs env [ l; lo; hi ] in
      a @ [ core "defined" args [] ]
  | Pure f ->
      let a, f = trans_form env f in
      a @ [ Pure f ]
  | Pred (name, ins, outs) ->
      let a, args = trans_exprs env (ins @ outs) in
      a @ [ pred name args ]
  | PointsTo { ptr; constr; typ } -> trans_points_to env typ ptr constr
  | Array { ptr; chunk; size; content; malloced } ->
      let ty = element env ptr chunk in
      let defined =
        List.exists
          (function
            | CAssert.Pure (IntsIn (l, SExpr (Int lo), SExpr (Int hi))) ->
                l = content && about_array env [ a ] l lo hi
            | _ -> false)
          conjs
      in
      let width = Expr.int (size_of env ty) in
      let a1, m = trans_expr env ptr in
      let a2, n = trans_expr env size in
      let a3, xs = trans_expr env content in
      let name = if defined then "i__array_defined" else "i__array" in
      a1 @ a2 @ a3
      @ pred name [ m; n; chunk_expr (array_chunk env ty); width; xs ]
        ::
        (if malloced then
           [ pred "i__malloced" [ m; fresh_lvar (); Expr.Infix.(n * width) ] ]
         else [])
  | Part { ptr; chunk; from; upto; value } ->
      let ty = element env ptr chunk in
      let size = size_of env ty in
      if not (0 <= from && from < upto && upto <= size) then
        refuse_in env
          "%a: the value has bytes 0 to %d, and a part is one or more of them"
          CAssert.pp a size;
      check_part_value env a ty value;
      let a1, m = trans_expr env ptr in
      let a2, v = trans_expr env value in
      let kind, args =
        match ty with
        | Integer name -> integer_cell env name
        | _ -> ("_pointer", [])
      in
      a1 @ a2
      @ [
          pred ("i__part" ^ kind)
            ((m :: args) @ [ Expr.int from; Expr.int upto; v ]);
        ]
  | Malloced (e, n) -> trans_about env "i__malloced" e n
  | Zeros (e, n) -> trans_about env "i__zeros" e n
  | Undefs (e, n) -> trans_about env "i__undefined" e n
  | Perm (e, level) ->
      let a1, m = trans_expr env e in
      let a2, level = trans_level env level in
      a1 @ a2 @ [ pred "i__perm" [ m; level ] ]

(** A predicate on a pointer and a number of bytes *)
and trans_about env name e n =
  let a1, m = trans_expr env e in
  let a2, n = trans_expr env n in
  let args =
    if name = "i__malloced" then [ m; fresh_lvar (); n ] else [ m; n ]
  in
  a1 @ a2 @ [ pred name args ]

(** {1 Proof steps} *)

(** The generator's own logical variables in [a] *)
let own_lvars a =
  Asrt.lvars a |> SS.elements
  |> List.filter (String.starts_with ~prefix:own_lvar)

(** What relates the names that an annotation has mentioned to the program *)
let related env =
  List.concat_map
    (fun (x, _) -> Option.value (Hashtbl.find_opt env.mentioned x) ~default:[])
    env.names

(** The generator's variables that a step with the assertion [a] binds. The
    values of the names that it mentions are bound already ({!trans_step}). *)
let own_binders env a =
  let values = own_lvars (related env) in
  List.filter (fun x -> not (List.mem x values)) (own_lvars a)

(** The logical variables that a step gives a value to *)
let bound_by : CLCmd.t -> string list = function
  | Assert (_, bindings) | Invariant { bindings; _ } ->
      List.filter Gillian.Utils.Names.is_lvar_name bindings
  (* each with the predicate's own name after it *)
  | Unfold { bindings; _ } -> List.map fst (Option.value bindings ~default:[])
  | _ -> []

(** Those that an annotation gives a value to, on whatever way through it *)
let rec binders : CLCmd.t -> string list = function
  | If (_, c1, c2) -> List.concat_map binders (c1 @ c2)
  | c -> bound_by c

(** Refuses a step that gives a new value to a logical variable that has one.
    The engine forgets the old value then, but not everywhere: a variable of the
    program that is known by the name changes its value with it, and what a
    specification says is read with the new one. *)
let rec check_bound env steps =
  let bind env x =
    Option.iter
      (refuse_in env "it binds %s, which %s names: bind another name" x)
      (List.assoc_opt x env.named);
    { env with named = (x, "a step before it") :: env.named }
  in
  let step env : CLCmd.t -> env = function
    | If (_, c1, c2) ->
        { env with named = check_bound env c1 @ check_bound env c2 }
    | c -> List.fold_left bind env (bound_by c)
  in
  (List.fold_left step env steps).named

(** What to do after an assertion [a], which leaves the generator's own
    predicates folded in the state. Elsewhere it holds what they stand for, and
    of an object that takes two of them the engine opens one by itself, not
    both. *)
let opened (a : Asrt.t) =
  let own : Asrt.atom -> string option = function
    | CorePred (name, _, _) ->
        Asrt.as_user_pred_name name
        |> Fun.flip Option.bind (fun name ->
               if String.starts_with ~prefix:"i__" name then Some name else None)
    | _ -> None
  in
  List.filter_map own a
  |> List.sort_uniq String.compare
  |> List.map (fun name -> LCmd.SL (GUnfold name))

let rec trans_lcmd env (c : CLCmd.t) : LCmd.t list =
  (* What the arguments of a step need is pure, so nothing is given up. *)
  let stated a =
    if a = [] then [] else [ LCmd.SL (Consume (a, own_binders env a)) ]
  in
  let args es =
    let a, es = trans_exprs env es in
    (stated a, es)
  in
  match c with
  | Apply (name, es) ->
      let a, es = args es in
      a @ [ SL (ApplyLem (name, es, [])) ]
  | Fold (name, es) ->
      let a, es = args es in
      a @ [ SL (Fold (name, List.map Option.some es, None)) ]
  | Unfold { pred; params; bindings; recursive } ->
      let a, es = args params in
      a @ [ SL (Unfold (pred, List.map Option.some es, bindings, recursive)) ]
  | Unfold_all name -> [ SL (GUnfold name) ]
  | Assert (a, bindings) ->
      List.iter
        (fun x ->
          if not (Gillian.Utils.Names.is_lvar_name x) then
            refuse_in env "assert binds logical variables, and %s is none" x)
        bindings;
      let a = trans_asrt env a in
      SL (SepAssert (a, bindings @ own_binders env a)) :: opened a
  | Branch f ->
      let a, f = trans_form env f in
      stated a @ [ Branch f ]
  | If (e, c1, c2) ->
      let a, e = trans_expr env e in
      let all = List.concat_map (trans_lcmd env) in
      stated a @ [ If (e, all c1, all c2) ]
  | Invariant _ -> refuse_in env "an invariant stands before a loop"
  | SymbExec -> [ SL SymbExec ]

(** A step in a body, after what relates the names that it mentions to the
    program's variables. That is pure, so nothing is given up. *)
let trans_step env c =
  let steps = trans_lcmd env c in
  match related env with
  | [] -> steps
  | a -> SL (Consume (a, own_lvars a)) :: steps

(** {1 Predicates, lemmas and specifications} *)

(** The names of a predicate's or a lemma's parameters, which are values *)
let parameters =
  List.map (fun x ->
      (x, fun () -> { value = Expr.PVar x; ty = None; related = [] }))

let trans_label { label; existentials } =
  let types =
    List.filter_map
      (fun (x, ty) -> Option.map (fun ty -> (Expr.LVar x, ty)) ty)
      existentials
  in
  let a = if types = [] then [] else [ Asrt.Types types ] in
  (a, (label, List.map fst existentials))

let trans_abs_pred ~path CAbsPred.{ name; params; ins_number; pure } =
  Pred.
    {
      pred_name = name;
      pred_source_path = Some path;
      pred_loc = None;
      pred_internal = false;
      pred_num_params = List.length params;
      pred_params = params;
      ins_number;
      pred_definitions = [];
      pred_facts = [];
      pred_guard = None;
      pred_pure = pure;
      pred_abstract = true;
      pred_nounfold = true;
    }

let trans_pred env ~path (p : CPred.t) =
  let env =
    {
      env with
      place = "the predicate " ^ p.name;
      names = parameters (List.map fst p.params);
    }
  in
  let definition (label, a) =
    match Option.map trans_label label with
    | None -> (None, trans_asrt env a)
    | Some (types, label) -> (Some label, types @ trans_asrt env a)
  in
  let rec split : Expr.t -> Expr.t list = function
    | BinOp (e1, And, e2) -> split e1 @ split e2
    | e -> [ e ]
  in
  let facts =
    match Option.map (trans_form env) p.facts with
    | None -> []
    | Some ([], f) -> split f
    | Some _ -> refuse_in env "its facts are not a formula"
  in
  (* The engine assumes the facts of a folded predicate, and does not ask for them
     where it folds one by itself. A definition that states them is not folded
     without them. *)
  let with_facts (label, a) =
    (label, a @ List.map (fun f -> Asrt.Pure f) facts)
  in
  Pred.
    {
      pred_name = p.name;
      pred_source_path = Some path;
      pred_loc = None;
      pred_internal = false;
      pred_num_params = List.length p.params;
      pred_params = p.params;
      ins_number = p.ins_number;
      pred_definitions =
        List.map (fun d -> with_facts (definition d)) p.definitions;
      pred_facts = facts;
      pred_guard = None;
      pred_pure = p.pure;
      pred_abstract = false;
      pred_nounfold = p.no_unfold;
    }

let trans_lemma env ~path (l : CLemma.t) =
  let env =
    { env with place = "the lemma " ^ l.name; names = parameters l.params }
  in
  let stated a = (trans_asrt env a, None) in
  let hypothesis = stated l.hypothesis in
  let proof steps =
    let names = SS.elements (Asrt.lvars (fst hypothesis)) in
    let named = List.map (fun x -> (x, "its hypothesis")) names in
    ignore (check_bound { env with named } steps);
    List.concat_map (trans_lcmd env) steps
  in
  Lemma.
    {
      lemma_name = l.name;
      lemma_params = l.params;
      lemma_source_path = Some path;
      lemma_existentials = [];
      lemma_internal = false;
      lemma_variant = None;
      lemma_specs =
        [
          {
            lemma_hyp = hypothesis;
            lemma_concs = List.map stated l.conclusions;
            lemma_spec_variant = None;
          };
        ];
      lemma_proof = Option.map proof l.proof;
      lemma_location = None;
    }

(** The [value] in the logic of the program's variable [x], of type [ty] *)
let of_variable env ?value x (ty : Facts.ty) =
  let value = Option.value value ~default:(Expr.LVar ("#i__" ^ x)) in
  let number t (low, high) =
    pred "i__integer_of"
      [ PVar x; Expr.string t; Expr.int_z low; Expr.int_z high; value ]
  in
  let relation =
    match ty with
    | Integer "_Bool" -> number "int32" (Z.zero, Z.one)
    | Integer name -> number name (range (integer env name))
    | Pointer _ -> pred "i__pointer" [ PVar x; value ]
    | (Void | Struct _ | Union _ | Array _ | Other _) as ty ->
        refuse_in env "%s is %a, which is not covered" x Facts.pp_ty ty
  in
  { value; ty = Some ty; related = [ relation ] }

(** A specification, and the C types that its [requires] shows of its logical
    variables *)
let trans_single_spec env (f : Facts.func) params (s : CSpec.st) =
  let relations = List.concat_map (fun (_, p) -> p.related) params in
  let names = List.map (fun (x, p) -> (x, fun () -> p)) params in
  let pre_env = learn { env with names } s.pre in
  let types, label =
    match Option.map trans_label s.spec_annot with
    | None -> ([], None)
    | Some (types, label) -> (types, Some label)
  in
  let post a =
    let result =
      match f.result with
      | Void -> []
      | ty ->
          let ret = of_variable env "ret" ty in
          [ ("ret", fun () -> ret) ]
    in
    let mentioned = Hashtbl.create 1 in
    let env = { pre_env with place = env.place ^ ", ensures"; mentioned } in
    let hidden x () =
      refuse_in env
        "the parameter %s has no value after the call; a requires names the \
         one before it, as in %s == #%s"
        x x x
    in
    let names = result @ List.map (fun (x, _) -> (x, hidden x)) names in
    let env = { env with names } in
    let a = trans_asrt env a in
    related env @ a
  in
  if s.posts = [] then refuse_in env "there is no ensures";
  ( Spec.
      {
        ss_pre = (types @ relations @ trans_asrt pre_env s.pre, None);
        ss_posts = List.map (fun a -> (post a, None)) s.posts;
        ss_variant = None;
        ss_flag = Flag.Normal;
        ss_to_verify = true;
        ss_label = label;
      },
    pre_env.logical )

(** Refuses a string literal in the procedures that [prog] verifies, since
    nothing sets one before a procedure that is verified by itself. A call runs
    the body of a function without a specification, so that is looked at too. *)
let refuse_literals env (prog : ('a, string) Prog.t) =
  let is_string l =
    List.exists (fun (s : Facts.literal) -> s.location = l) env.facts.strings
  in
  let c_name procedure =
    List.find_map
      (fun (f : Facts.func) ->
        if f.procedure = procedure then Some f.name else None)
      env.facts.functions
    |> Option.value ~default:procedure
  in
  let seen = Hashtbl.create 7 in
  let visitor =
    object (self)
      inherit [_] Visitors.iter as super

      method! visit_Loc name l =
        if is_string l then
          refuse "the function %s uses a string literal, which is not covered"
            (c_name name)

      method! visit_String name callee =
        super#visit_String name callee;
        match Hashtbl.find_opt prog.procs callee with
        | Some proc
          when proc.proc_spec = None && not (Hashtbl.mem prog.only_specs callee)
          -> self#body proc
        | _ -> ()

      method body (proc : ('a, string) Proc.t) =
        if not (Hashtbl.mem seen proc.proc_name) then (
          Hashtbl.add seen proc.proc_name ();
          Array.iter
            (fun (_, _, cmd) -> self#visit_cmd proc.proc_name cmd)
            proc.proc_body)
    end
  in
  Hashtbl.iter
    (fun _ (proc : ('a, string) Proc.t) ->
      if proc.proc_spec <> None then visitor#body proc)
    prog.procs

(** The compiler's reason to refuse the function, which its procedure fails with
*)
let refusal (proc : ('a, string) Proc.t) =
  Array.find_map
    (function
      | _, _, Cmd.Fail (_, [ Expr.Lit (String reason) ]) -> Some reason
      | _ -> None)
    proc.proc_body

(** What a run of [verify] on [prog] takes for true and does not check, a line
    for each: specifications, lemmas, and the facts of predicates. The engine
    adds what an annotation imports to the tables of [prog], so the answer is
    asked for when the run has ended. The facts of a predicate from the C file
    are not among them, since its definitions state them ({!trans_pred}). *)
let taken_on_trust (facts : Facts.t) (prog : ('a, string) Prog.t) =
  let names table = List.of_seq (Hashtbl.to_seq_keys table) in
  let from_c =
    let specs = names prog.only_specs and lemmas = names prog.lemmas in
    let preds = names prog.preds in
    fun kind name ->
      List.mem name
        (match kind with
        | `Spec -> specs
        | `Lemma -> lemmas
        | `Pred -> preds)
  in
  let line ?(verb = "is") what path why =
    Fmt.str "The %s%a %s taken on trust. %s" what
      Fmt.(option (any ", in " ++ string ++ any ","))
      (Option.map Filename.basename path)
      verb why
  in
  let internal = "It is marked as internal." in
  let axiomatic (spec : Spec.t) =
    let name = spec.spec_name in
    match
      List.find_opt (fun (f : Facts.func) -> f.procedure = name) facts.functions
    with
    | Some f when from_c `Spec name ->
        line
          ("specification of " ^ f.name)
          None
          (if f.declared then "The function is only declared."
           else if f.refused then
             let reason =
               Option.bind (Hashtbl.find_opt prog.procs name) refusal
             in
             "The compiler does not translate the function: "
             ^ Option.value reason ~default:"it gives no reason"
           else "The body of the function is not looked at.")
    | _ ->
        let file (l : Gillian.Utils.Location.t) = l.loc_source in
        line
          ("specification of " ^ name)
          (Option.map file spec.spec_location)
          "It is axiomatic in the file that is imported."
  in
  let imported (proc : ('a, string) Proc.t) =
    match proc.proc_spec with
    | Some spec when proc.proc_internal || not spec.spec_to_verify ->
        Some
          (line
             ("specification of " ^ proc.proc_name)
             proc.proc_source_path
             (if spec.spec_to_verify then internal
              else "The file is imported without \"verify\"."))
    | _ -> None
  in
  let lemma (l : Lemma.t) =
    let path =
      if from_c `Lemma l.lemma_name then None else l.lemma_source_path
    in
    let line = line ("lemma " ^ l.lemma_name) path in
    if l.lemma_proof = None then Some (line "It has no proof.")
    else if l.lemma_internal then Some (line internal)
    else None
  in
  let pred (p : Pred.t) =
    if p.pred_facts = [] || from_c `Pred p.pred_name then None
    else
      Some
        (line ~verb:"are"
           ("facts of the predicate " ^ p.pred_name)
           p.pred_source_path "They are not checked wherever it is folded.")
  in
  let all f table =
    List.filter_map f (List.of_seq (Hashtbl.to_seq_values table))
  in
  fun () ->
    List.concat_map (List.sort compare)
      [
        all (fun s -> Some (axiomatic s)) prog.only_specs;
        all imported prog.procs;
        all lemma prog.lemmas;
        all pred prog.preds;
      ]

(** The specification of [s.fname], and the C types of its logical variables.
    The parameters are named as in the program, but for a function that is only
    declared, whose parameters the compiler does not name. *)
let trans_spec env ~axiomatic (s : CSpec.t) =
  let env = { env with place = "the specification of " ^ s.fname } in
  let f =
    match
      List.find_opt
        (fun (f : Facts.func) -> f.name = s.fname)
        env.facts.functions
    with
    | Some f -> f
    | None -> refuse_in env "the program has no such function"
  in
  if f.refused && not axiomatic then
    refuse_in env "the compiler does not translate the function";
  if f.declared && not axiomatic then
    refuse_in env
      "the function is only declared: a specification to rely on is an \
       axiomatic one";
  let due = List.map (fun (p : Facts.parameter) -> p.name) f.parameters in
  if
    List.compare_lengths due s.params <> 0
    || ((not f.declared) && due <> s.params)
  then
    refuse_in env "the function's parameters are (%a)"
      Fmt.(list ~sep:(any ", ") string)
      due;
  let variables =
    if f.declared then s.params
    else List.map (fun (p : Facts.parameter) -> p.variable) f.parameters
  in
  let params =
    List.map2
      (fun (name, variable) (p : Facts.parameter) ->
        (name, of_variable env variable p.ty))
      (List.combine s.params variables)
      f.parameters
  in
  let spec_sspecs, logical =
    List.split (List.map (trans_single_spec env f params) s.sspecs)
  in
  ( Spec.
      {
        spec_name = f.procedure;
        spec_params = variables;
        spec_sspecs;
        spec_incomplete = false;
        spec_to_verify = not axiomatic;
        spec_location = None;
      },
    List.concat logical )

(** {1 The annotations in a body} *)

(** The procedure that the compiler's calls for [__builtin_annot] name. None has
    this name, and {!trans_body} puts something in the place of each call. *)
let annotation_procedure = "__builtin_annot"

(** A name that can stand in an annotation. [variable] holds the value, or, for
    one [in_memory], the capability to its block. *)
type visible = { name : string; variable : string; in_memory : bool }

(** The loop after an annotation: the label of its first command, and the names
    there *)
type loop = { label : string; at_head : visible list }

(** One annotation, which stands at [place], and the names and the loop that it
    can be about *)
type annotation = {
  text : string;
  place : string;
  visible : visible list;
  loop : loop option;
}

(** The arguments of a call that the compiler prints *)
let annotation_of (args : Expr.t list) =
  let rec lists : Expr.t -> Expr.t = function
    | Lit (LList l) -> EList (List.map (fun x -> lists (Lit x)) l)
    | EList l -> EList (List.map lists l)
    | e -> e
  in
  let malformed () =
    Fmt.failwith "the compiler's annotation is not one that is known: %a"
      Fmt.(list ~sep:comma Expr.pp)
      args
  in
  let visible : Expr.t -> visible = function
    | EList [ Lit (String name); Lit (String variable); Lit (String kind) ] ->
        { name; variable; in_memory = kind = "block" }
    | _ -> malformed ()
  in
  match List.map lists args with
  | [ Lit (String text); Lit (String place); EList names; EList loop ] ->
      let loop =
        match loop with
        | [] -> None
        (* the last are the variables that the loop changes *)
        | [ Lit (String label); EList names; EList _ ] ->
            Some { label; at_head = List.map visible names }
        | _ -> malformed ()
      in
      {
        text;
        place = Filename.basename place;
        visible = List.map visible names;
        loop;
      }
  | _ -> malformed ()

(** [env] for an annotation in the body of [f], with the names [visible] *)
let env_in_body (env : env) (f : Facts.func) place visible =
  let env = { env with place; mentioned = Hashtbl.create 7 } in
  let name { name = x; variable; in_memory } =
    let value =
      match fresh_lvar () with
      | LVar fresh -> Expr.LVar (fresh ^ "_" ^ x)
      | e -> e
    in
    ( x,
      fun () ->
        let { ty; _ } : Facts.variable =
          List.find
            (fun (v : Facts.variable) -> v.variable = variable)
            f.variables
        in
        match ty with
        | Array (element, _) when in_memory ->
            of_variable env ~value variable (Pointer element)
        | _ when in_memory ->
            refuse_in env
              "%s has no value here: it is kept in memory, since the program \
               takes its address or since it is a structure"
              x
        | ty -> of_variable env ~value variable ty )
  in
  { env with names = List.map name visible }

(** Refuses an invariant that does not bind the logical variables [logical],
    which have no value before it: they would be parameters of its predicate
    ({!trans_invariant}), and the engine could not fold it. *)
let refuse_unbound (env : env) logical =
  if logical <> [] then
    refuse_in env
      "not every way to the loop gives a value to %s, which the invariant does \
       not bind: bind it and say what holds of it"
      (String.concat " and " logical)

(** An invariant, as a predicate of its own: the commands for the head of its
    loop.

    The engine unfolds a predicate in an invariant only if it has one
    definition, and those of a pointer have several: it is NULL or a capability.
    In a predicate, all of them are unfolded.

    The parameters are the program's variables and the logical ones that the
    annotation does not bind, and what it binds is what the predicate gives. *)
let trans_invariant (env : env) ~proc loop bindings asrt =
  let logical, program =
    List.partition Gillian.Utils.Names.is_lvar_name bindings
  in
  let bound =
    List.map
      (fun x ->
        match List.find_opt (fun v -> v.name = x) loop.at_head with
        | None -> refuse_in env "%s has no meaning at the head of the loop" x
        | Some { in_memory = true; _ } ->
            refuse_in env
              "%s is kept in memory, and is not bound: the invariant states \
               its content"
              x
        | Some v -> v.variable)
      program
  in
  let lvars a =
    SS.elements (Asrt.lvars a)
    |> List.filter (fun x -> not (String.starts_with ~prefix:own_lvar x))
  in
  let a = trans_asrt env asrt in
  refuse_unbound env
    (List.filter
       (fun x -> not (List.mem x logical || List.mem x env.given))
       (lvars a));
  let a = related env @ a in
  let given, ins = List.partition (fun x -> List.mem x logical) (lvars a) in
  let bare x = String.sub x 1 (String.length x - 1) in
  let param x = "i__" ^ bare x in
  let with_params =
    object
      inherit [_] Visitors.endo as super

      method! visit_expr () e =
        match e with
        | LVar x when List.mem x (given @ ins) -> PVar (param x)
        | e -> super#visit_expr () e
    end
  in
  let ins =
    match
      List.map (fun x -> (x, Expr.PVar x)) (SS.elements (Asrt.pvars a))
      @ List.map (fun x -> (param x, Expr.LVar x)) ins
    with
    (* the engine folds one that takes nothing again and again *)
    | [] -> [ ("i__nothing", Expr.zero_i) ]
    | ins -> ins
  in
  let params =
    List.map (fun x -> (x, None)) (List.map fst ins @ List.map param given)
  in
  let name = Fmt.str "i__invariant_%s_%s" proc loop.label in
  Hashtbl.replace env.own_preds name
    Pred.
      {
        pred_name = name;
        pred_source_path = None;
        pred_loc = None;
        pred_internal = true;
        pred_num_params = List.length params;
        pred_params = params;
        ins_number = List.length ins;
        pred_definitions = [ (None, with_params#visit_assertion () a) ];
        pred_facts = [];
        pred_guard = None;
        pred_pure = false;
        pred_abstract = false;
        pred_nounfold = true;
      };
  let args = List.map snd ins in
  let known = List.map Option.some args in
  let var x = Expr.LVar x in
  [
    LCmd.SL
      (Invariant ([ pred name (args @ List.map var given) ], bound @ given));
    SL (Unfold (name, known, None, false));
  ]

(** The arguments of the annotation that the command [cmd] is *)
let annotation_args (cmd : string Cmd.t) =
  match cmd with
  | Call ({ fun_name = Lit (String name); args; _ }, _)
    when name = annotation_procedure -> Some args
  | _ -> None

(** [proc] with what [f] gives in the place of each of its annotations, from the
    place of the command *)
let replace_annotations f (proc : ('a, string) Proc.t) =
  let command i ((annot, label, cmd) as c) =
    if Option.is_some (annotation_args cmd) then f i annot label else [ c ]
  in
  let body = List.mapi command (Array.to_list proc.proc_body) in
  { proc with proc_body = Array.of_list (List.concat body) }

(** Takes the annotations out of the bodies of [prog], and answers whether there
    was one. *)
let drop_annotations (prog : ('a, string) Prog.t) =
  let found = ref false in
  let drop _ annot label =
    found := true;
    [ (annot, label, Cmd.Skip) ]
  in
  Hashtbl.filter_map_inplace
    (fun _ proc -> Some (replace_annotations drop proc))
    prog.procs;
  !found

(** Whether [step] gives a value to a logical variable *)
let rec gives_names (step : LCmd.t) =
  match step with
  | If (_, c1, c2) -> List.exists gives_names (c1 @ c2)
  | SL (Invariant (_, xs) | SepAssert (_, xs) | Consume (_, xs)) ->
      List.exists Gillian.Utils.Names.is_lvar_name xs
  | SL (Unfold (_, _, Some (_ :: _), _)) -> true
  | _ -> false

(** [proc], the procedure of [f], with GIL in the place of its annotations. In
    [env] is what the specification shows of its logical variables. *)
let trans_body
    (env : env)
    (f : Facts.func)
    (proc : (Annot.Basic.t, string) Proc.t) =
  let so_far = ref env in
  let invariants = Hashtbl.create 3 in
  let heads = ref [] in
  let command c = Cmd.Logic c in
  let read (_, _, cmd) =
    let read args =
      let a = annotation_of args in
      let step = Reader.of_text ~place:a.place a.text in
      let kind =
        match step with
        | Invariant _ -> "invariant"
        | _ -> "annotation"
      in
      (a, step, Fmt.str "the %s at %s" kind a.place)
    in
    Option.map read (annotation_args cmd)
  in
  let annotations = Array.map read proc.proc_body in
  let names =
    let binds = function
      | Some (_, step, place) -> List.map (fun x -> (x, place)) (binders step)
      | None -> []
    in
    let head = function
      | Some ({ loop = Some loop; _ }, CLCmd.Invariant _, _) -> Some loop.label
      | _ -> None
    in
    Loops.names proc
      ~heads:(List.filter_map head (Array.to_list annotations))
      ~binds:(Array.map binds annotations)
  in
  let trans i annot label =
    let a, read, place = Option.get annotations.(i) in
    if proc.proc_spec = None then
      refuse
        "%s: the function %s has no specification, and a function with an \
         annotation in its body needs one"
        place f.name;
    let given, named, again = names.(i) in
    let env =
      { env with given = env.given @ given; named = env.named @ named }
    in
    let within visible bindings asrt =
      let logical = !so_far.logical in
      let env = env_in_body { env with logical } f place visible in
      if not again then ignore (check_bound env [ read ]);
      let kept (x, _) = not (List.mem x bindings) in
      let env = { env with logical = List.filter kept env.logical } in
      let env = Option.fold ~none:env ~some:(learn env) asrt in
      so_far := { !so_far with logical = env.logical };
      env
    in
    let check_once steps =
      if again && List.exists gives_names steps then
        refuse
          "%s: it gives values to names, and is in a loop without an \
           invariant, which would do that in each round: give that loop one \
           too"
          place
    in
    match read with
    | Invariant { bindings; assertion } ->
        let loop =
          match a.loop with
          | Some loop -> loop
          | None ->
              refuse
                "%s: no loop that is repeated follows the invariant, with only \
                 straight code between"
                place
        in
        if Hashtbl.mem invariants loop.label then
          refuse "%s: the loop has two invariants" place;
        let env = within loop.at_head bindings (Some assertion) in
        let at_head =
          trans_invariant env ~proc:f.procedure loop bindings assertion
        in
        check_once at_head;
        Hashtbl.add invariants loop.label (annot, at_head);
        heads := { Loops.label = loop.label; place } :: !heads;
        [ (annot, label, Cmd.Skip) ]
    | step ->
        let bindings, asrt =
          match step with
          | Assert (a, _) -> (bound_by step, Some a)
          | _ -> (bound_by step, None)
        in
        let env = within a.visible bindings asrt in
        let steps = trans_step env step in
        check_once steps;
        (annot, label, Cmd.Skip)
        :: List.map (fun c -> (annot, None, command c)) steps
  in
  let proc = replace_annotations trans proc in
  let at_heads =
    List.concat_map
      (fun ((annot, label, cmd) as c) ->
        match Option.bind label (Hashtbl.find_opt invariants) with
        | None -> [ c ]
        | Some (annot', invariant) ->
            List.mapi
              (fun i c -> (annot', (if i = 0 then label else None), command c))
              invariant
            @ [ (annot, None, cmd) ])
      (Array.to_list proc.proc_body)
  in
  match Loops.mark !heads { proc with proc_body = Array.of_list at_heads } with
  | proc -> proc
  | exception Loops.Refused reason -> refuse "%s" reason

(** [prog] with the annotations of the C file [path] *)
let annotate
    ~path
    (facts : Facts.t)
    (annots : CProg.t)
    (prog : (Annot.Basic.t, string) Prog.t) =
  let env =
    {
      facts;
      place = "";
      names = [];
      mentioned = Hashtbl.create 7;
      logical = [];
      given = [];
      named = [];
      own_preds = Hashtbl.create 7;
    }
  in
  let add table kind name x =
    if Hashtbl.mem table name then refuse "two %s %s" kind name;
    Hashtbl.add table name x
  in
  let add_pred (p : Pred.t) = add prog.preds "predicates" p.pred_name p in
  List.iter (fun p -> add_pred (trans_pred env ~path p)) annots.preds;
  List.iter (fun p -> add_pred (trans_abs_pred ~path p)) annots.abs_preds;
  List.iter
    (fun l ->
      let l = trans_lemma env ~path l in
      add prog.lemmas "lemmas" l.lemma_name l)
    annots.lemmas;
  List.iter
    (fun s ->
      let s, _ = trans_spec env ~axiomatic:true s in
      add prog.only_specs "specifications of" s.spec_name s)
    annots.only_specs;
  let before_body = Hashtbl.create 7 in
  List.iter
    (fun (s : CSpec.t) ->
      let spec, logical = trans_spec env ~axiomatic:false s in
      (* one "requires" may give a value to a name that another does not have *)
      let of_pre (s : Spec.st) = Asrt.lvars (fst s.ss_pre) in
      let pres = List.map of_pre spec.spec_sspecs in
      let over join = List.fold_left join (List.hd pres) (List.tl pres) in
      let given = SS.elements (over SS.inter) in
      let named =
        List.map
          (fun x -> (x, "the specification"))
          (SS.elements (over SS.union))
      in
      Hashtbl.replace before_body spec.spec_name
        { env with logical; given; named };
      let proc = Hashtbl.find prog.procs spec.spec_name in
      if
        Option.is_some proc.proc_spec
        || Hashtbl.mem prog.only_specs spec.spec_name
      then refuse "two specifications of %s" s.fname;
      Hashtbl.replace prog.procs spec.spec_name
        { proc with proc_spec = Some spec })
    annots.specs;
  List.iter
    (fun (f : Facts.func) ->
      let env =
        Option.value (Hashtbl.find_opt before_body f.procedure) ~default:env
      in
      Option.iter
        (fun proc ->
          Hashtbl.replace prog.procs f.procedure (trans_body env f proc))
        (Hashtbl.find_opt prog.procs f.procedure))
    facts.functions;
  refuse_literals env prog;
  List.iter
    (fun (f : Facts.func) ->
      if f.declared && not (Hashtbl.mem prog.only_specs f.procedure) then
        refuse
          "%s is called and only declared, and has no axiomatic specification"
          f.name)
    facts.functions;
  Hashtbl.iter (fun _ p -> add_pred p) env.own_preds;
  let imports =
    List.map
      (fun (file, verify) ->
        (Filename.concat (Filename.dirname path) file, verify))
      annots.imports
  in
  {
    prog with
    imports = (prog.imports @ [ ("logic_cap.gil", false) ]) @ imports;
  }
