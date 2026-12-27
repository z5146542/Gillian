(* We do these operations in a separate file so that we do not clutter gilgen *)
open Gillian.Gil_syntax
open CConstants
open CLogic
open Compcert
open CompileState
module Str_set = Gillian.Utils.Containers.SS
module CoreP = Constr.Core
open Expr.Infix

let id_of_string = Camlcoq.intern_string
let true_name = Camlcoq.extern_atom
let loc_param_name = "loc"
let ofs_param_name = "ofs"

let pred_name_of_struct struct_name =
  Prefix.generated_preds ^ "struct_" ^ struct_name

let rec_pred_name_of_struct struct_name =
  Prefix.generated_preds ^ "rec_struct_" ^ struct_name

let opt_rec_pred_name_of_struct struct_name =
  Prefix.generated_preds ^ "opt_rec_struct_" ^ struct_name

let fresh_lvar ?(fname = "") () =
  let pre = Utils.Names.lvar_prefix ^ "i_" in
  Generators.gen_str ~fname pre

let rec split3_expr_comp = function
  | [] -> ([], [], [])
  | (x, y, z) :: l ->
      let rx, ry, rz = split3_expr_comp l in
      (x @ rx, y @ ry, z :: rz)

let ( ++ ) = Expr.Infix.( + )

let to_assrt_of_gen_form = function
  | Expr.Lit (Bool true) -> Asrt.Emp
  | f -> Pure f

let ( #== ) e1 e2 = to_assrt_of_gen_form (e1 == e2)

let types t e =
  let static_error () =
    Fmt.failwith "Statically infered that %a should be of type %s" Expr.pp e
      (Type.str t)
  in
  match e with
  | Expr.PVar _ | LVar _ -> Asrt.Types [ (e, t) ]
  | Lit l when t <> Literal.type_of l -> static_error ()
  | ALoc _ when t <> ObjectType -> static_error ()
  | EList _ when t <> ListType -> static_error ()
  | LstSub _ when t <> ListType -> static_error ()
  | ESet _ when t <> SetType -> static_error ()
  | BinOp _ | UnOp _ | NOp _ ->
      static_error () (* Maybe a more precise message ? *)
  | _ -> Emp

type gil_annots = {
  preds : Pred.t list;
  specs : Spec.t list;
  onlyspecs : Spec.t list;
  lemmas : Lemma.t list;
  bispecs : BiSpec.t list;
  cenv : Ctypes.composite_env;
  imports : (string * bool) list;
  global_levels : (string * Z.t) list;
      (** The permission level of each global, as CompCert gives it *)
}

let empty =
  {
    preds = [];
    specs = [];
    bispecs = [];
    onlyspecs = [];
    lemmas = [];
    cenv = Maps.PTree.empty;
    imports = [];
    global_levels = [];
  }

let get_structs_not_annot struct_types =
  let get_name (Ctypes.Composite (id, _, _, _)) = true_name id in
  let struct_names = List.map get_name struct_types in
  let already_annot = !already_annot_structs in
  let structs_not_annot =
    List.filter
      (fun name -> Stdlib.not (Str_set.mem name already_annot))
      struct_names
  in
  let newly_annot =
    Str_set.union already_annot (Str_set.of_list structs_not_annot)
  in
  already_annot_structs := newly_annot;
  structs_not_annot

(* Custom Ctypes.access_mode function for our custom Chunk type *)
let access_mode_by_value =
  let open Ctypes in
  function
  | Tint (i, s, _) -> (
      match i with
      | I8 -> (
          match s with
          | Signed -> Some Chunk.Mint8signed
          | Unsigned -> Some Chunk.Mint8unsigned)
      | I16 -> (
          match s with
          | Signed -> Some Chunk.Mint16signed
          | Unsigned -> Some Chunk.Mint16unsigned)
      | I32 -> Some Chunk.Mint32
      | IBool -> Some Chunk.Mint8unsigned)
  | Tlong (_, _) -> Some Chunk.Mint64
  | Tfloat (f, _) -> (
      match f with
      | F32 -> Some Chunk.Mfloat32
      | F64 -> Some Chunk.Mfloat64)
  | Tpointer (_, _) -> Some Chunk.Mptr
  | _ -> None

(* The range of the value a C integer of type [typ] holds, as an [int] or a
   [long] representative: a type narrower than [int] holds its own values; an
   [int] or a [long] of either signedness holds the signed representative of
   its word. *)
let range_of_int_type =
  let open Ctypes in
  let signed b =
    let h = Z.shift_left Z.one (Stdlib.( - ) b 1) in
    (Z.neg h, Z.pred h)
  in
  let unsigned b = (Z.zero, Z.pred (Z.shift_left Z.one b)) in
  function
  | Tint (I8, Signed, _) -> Some (signed 8)
  | Tint (I8, Unsigned, _) -> Some (unsigned 8)
  | Tint (I16, Signed, _) -> Some (signed 16)
  | Tint (I16, Unsigned, _) -> Some (unsigned 16)
  | Tint (IBool, _, _) -> Some (Z.zero, Z.one)
  | Tint (I32, _, _) -> Some (signed 32)
  | Tlong _ -> Some (signed 64)
  | _ -> None

let int_range =
  let h = Z.shift_left Z.one 31 in
  (Z.neg h, Z.pred h)

let long_range =
  let h = Z.shift_left Z.one 63 in
  (Z.neg h, Z.pred h)

let range_asrt (lo, hi) e =
  Asrt.Pure Expr.Infix.(Expr.int_z lo <= e && e <= Expr.int_z hi)

(* The range of a pointer's offset, CompCert's [Ptrofs.unsigned]. *)
let ptrofs_range = (Z.zero, Z.pred (Z.shift_left Z.one 64))

let assert_of_member cenv members id typ =
  let open Ctypes in
  let field_name = true_name id in
  let pvloc = Expr.PVar loc_param_name in
  let pvofs = Expr.PVar ofs_param_name in
  let pvmember = Expr.PVar field_name in
  let fo =
    match field_offset cenv id members with
    | Errors.OK (f, Full) -> Expr.int_z (ValueTranslation.int_of_z f)
    | Errors.OK _ -> Fmt.failwith "Unsupported: bitfield members"
    | Errors.Error e ->
        Fmt.failwith "Invalid member offset : %a@?" Driveraux.print_error e
  in
  (* The following bit of code should be refactored to be made cleaner ... *)
  match typ with
  | Tstruct (struct_id, _) ->
      let struct_name = true_name struct_id in
      let pred_name = pred_name_of_struct struct_name in
      let arg_number =
        List.length (Option.get (Maps.PTree.get struct_id cenv)).co_members
      in
      let args_without_ins =
        List.init arg_number (fun k ->
            Expr.LVar ("i__" ^ field_name ^ "_" ^ string_of_int k))
      in
      let list_is_components = pvmember#==(Expr.list args_without_ins) in
      let ofs = Expr.Infix.(pvofs + fo) in
      let pred_call =
        Asrt.pred pred_name (pvloc :: ofs :: args_without_ins) []
      in
      [ list_is_components; pred_call ]
  | Tarray (ty, n, _) ->
      let n = ValueTranslation.int_of_z n in
      let n_e = Expr.int_z n in
      let chunk =
        match access_mode_by_value ty with
        | Some chunk -> chunk
        | _ -> failwith "Array in a structure containing complicated types"
      in
      [
        Constr.Core.array ~loc:pvloc ~ofs:(pvofs ++ fo) ~chunk ~size:n_e
          ~sval_arr:pvmember;
      ]
  | _ ->
      let mk t v = Expr.list [ Expr.string t; v ] in
      let field_val_name = "i__" ^ field_name ^ "_v" in
      let lvval = Expr.LVar field_val_name in
      let e_to_use, getter_or_type_pred =
        let open Internal_Predicates in
        let open VTypes in
        match typ with
        | Tint _ -> (mk int_type lvval, Asrt.pred int_get [ pvmember; lvval ] [])
        | Tlong _ ->
            (mk long_type lvval, Asrt.pred long_get [ pvmember; lvval ] [])
        | Tfloat _ ->
            (mk float_type lvval, Asrt.pred float_get [ pvmember; lvval ] [])
        | Tpointer _ -> (pvmember, Asrt.pred is_ptr_opt [ pvmember ] [])
        | _ ->
            failwith
              (Printf.sprintf "unhandled struct field type for now : %s"
                 (PrintCsyntax.name_cdecl field_name typ))
      in
      let chunk =
        match access_mode_by_value typ with
        | Some chunk -> chunk
        | _ -> failwith "Invalid access mode for some type"
      in
      let ga_asrt =
        CoreP.single ~loc:pvloc ~ofs:(pvofs ++ fo) ~chunk ~sval:e_to_use
      in
      let range =
        match range_of_int_type typ with
        | Some r -> [ range_asrt r lvval ]
        | None -> []
      in
      (getter_or_type_pred :: range) @ [ ga_asrt ]

let assert_of_hole (low, high) =
  let pvloc = Expr.PVar loc_param_name in
  let pvoffs = Expr.PVar ofs_param_name in
  let num k = Expr.Lit (Int k) in
  CoreP.hole ~loc:pvloc ~low:(pvoffs ++ num low) ~high:(pvoffs ++ num high)

let gen_pred_of_struct cenv ann struct_name =
  let pred_name = pred_name_of_struct struct_name in
  (* The location and offset (the first two parameters) are the ins *)
  let ins_number = 2 in
  let id = id_of_string struct_name in
  let comp_opt = Maps.PTree.get id cenv in
  let comp =
    match comp_opt with
    | None -> Fmt.failwith "Structure %s is undefined !" struct_name
    | Some c -> c
  in
  let open Ctypes in
  let () =
    match comp.co_su with
    | Union -> failwith "union shouldn't be handled by this function"
    | Struct -> ()
  in
  let first_params =
    [
      (loc_param_name, Some Type.ObjectType); (ofs_param_name, Some Type.IntType);
    ]
  in
  let struct_params =
    comp.co_members
    |> List.map @@ function
       | Member_plain (i, _) -> (true_name i, Some Type.ListType)
       | Member_bitfield _ -> failwith "Unsupported bitfield members"
  in
  let pred_params = first_params @ struct_params in
  let pred_num_params = List.length pred_params in
  let def_without_holes =
    comp.co_members
    |> List.concat_map @@ function
       | Member_plain (id, typ) -> assert_of_member cenv comp.co_members id typ
       | Member_bitfield _ -> failwith "Unsupported bitfield members"
  in
  let fo idp =
    match field_offset cenv idp comp.co_members with
    | Errors.OK (f, Full) -> ValueTranslation.int_of_z f
    | Errors.OK _ -> failwith "Unsupported bitfield members"
    | Errors.Error e ->
        failwith
          (Format.asprintf "Invalid member offset : %a@?" Driveraux.print_error
             e)
  in
  let sz t = ValueTranslation.int_of_z (sizeof cenv t) in
  let rec get_holes memb =
    match memb with
    | [] -> []
    | [ _a ] -> []
    | Member_plain (ida, t) :: (Member_plain (idb, _) :: _ as r) ->
        let end_a = Z.add (fo ida) (sz t) in
        let start_b = fo idb in
        if Stdlib.( < ) end_a start_b then (end_a, start_b) :: get_holes r
        else get_holes r
    | _ -> failwith "Unsupported bitfield members"
  in

  (* Padding after the last member is a hole too, so that the predicate covers
     the whole struct. *)
  let trailing =
    match List.rev comp.co_members with
    | Member_plain (id, t) :: _ ->
        let end_last = Z.add (fo id) (sz t) in
        let size = ValueTranslation.int_of_z comp.co_sizeof in
        if Stdlib.( < ) end_last size then [ (end_last, size) ] else []
    | _ -> []
  in
  let holes = get_holes comp.co_members @ trailing in
  let holes_asserts = List.map assert_of_hole holes in
  let def = holes_asserts @ def_without_holes in
  (* TODO (Alexis): How to handle changes in structs? *)
  let n_pred =
    Pred.
      {
        pred_name;
        pred_source_path = None;
        pred_loc = None;
        pred_internal = true;
        ins_number;
        pred_num_params;
        pred_params;
        pred_facts = [ (* FIXME: there are probably some facts to get *) ];
        pred_guard = None;
        pred_pure = false;
        pred_abstract = false;
        pred_nounfold = false;
        pred_definitions = [ (None, def) ];
      }
  in
  { ann with preds = n_pred :: ann.preds }

let trans_binop : CBinOp.t -> BinOp.t = function
  | LstCons -> failwith "LstCons shouldn't be compiled that way"
  | LstCat -> failwith "LstCat shouldn't be compiled that way"
  | PtrPlus -> failwith "PtrPlus shouldn't be compiled that way"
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

let trans_unop : CUnOp.t -> UnOp.t = function
  | LstLen -> LstLen
  | Not -> Not

let trans_nop : CNOp.t -> NOp.t = function
  | SetUnion -> SetUnion

let trans_simpl_expr : CSimplExpr.t -> Expr.t = function
  | PVar s -> PVar s
  | LVar s -> LVar s
  | Loc s -> Lit (Loc s)
  | Int i -> Lit (Int i)
  | Bool b -> Lit (Bool b)
  | String s -> Lit (String s)

(* The first element of the result should be a pure assertion : either a formula, or overlapping assertions,
   The second element is the list of created variables, the third is the expression to be used
*)
let trans_sval (sv : CSVal.t) : Asrt.t * Var.t list * Expr.t =
  let open CConstants.VTypes in
  let mk str v = Expr.EList [ Expr.Lit (String str); v ] in
  let tnum = types Type.NumberType in
  let tint = types Type.IntType in
  let tloc = types Type.ObjectType in
  let tse = trans_simpl_expr in
  match sv with
  | CSVal.Sint se ->
      let eg = tse se in
      ([ tint eg; range_asrt int_range eg ], [], mk int_type (tse se))
  | Slong se ->
      let eg = tse se in
      ([ tint eg; range_asrt long_range eg ], [], mk long_type (tse se))
  | Ssingle se ->
      let eg = tse se in
      ([ tnum eg ], [], mk single_type (tse se))
  | Sfloat se ->
      let eg = tse se in
      ([ tnum eg ], [], mk float_type (tse se))
  | Sptr (se1, se2) ->
      let eg1, eg2 = (tse se1, tse se2) in
      ( [ tloc eg1; tint eg2; range_asrt ptrofs_range eg2 ],
        [],
        Expr.EList [ tse se1; tse se2 ] )
  | Sfunptr symb ->
      let loc = Global_env.location_of_symbol symb in
      let ptr = Expr.EList [ Lit (Loc loc); Expr.zero_i ] in
      ([], [], ptr)

(** Returns assertions that are necessary to define the expression, the created
    variable for binding when necessary, and the used expression *)
let rec trans_expr (e : CExpr.t) : Asrt.t * Var.t list * Expr.t =
  match e with
  | CExpr.SExpr se -> ([], [], trans_simpl_expr se)
  | SVal sv -> trans_sval sv
  | EList el ->
      let asrt, vars, elp = split3_expr_comp (List.map trans_expr el) in
      (asrt, vars, Expr.EList elp)
  | ESet es ->
      let asrt, vars, elp = split3_expr_comp (List.map trans_expr es) in
      (asrt, vars, Expr.ESet elp)
  | BinOp (e1, LstCat, e2) ->
      let a1, v1, eg1 = trans_expr e1 in
      let a2, v2, eg2 = trans_expr e2 in
      (a1 @ a2, v1 @ v2, Expr.list_cat eg1 eg2)
  | BinOp (e1, LstCons, e2) ->
      let a1, v1, eg1 = trans_expr e1 in
      let a2, v2, eg2 = trans_expr e2 in
      (a1 @ a2, v1 @ v2, Expr.list_cat (EList [ eg1 ]) eg2)
  | BinOp (e1, PtrPlus, e2) -> (
      let a1, v1, ptr = trans_expr e1 in
      let a2, v2, to_add = trans_expr e2 in
      match ptr with
      | Expr.EList [ loc; ofs ] ->
          (a1 @ a2, v1 @ v2, Expr.EList [ loc; Expr.Infix.( + ) ofs to_add ])
      | ptr ->
          let res_lvar = fresh_lvar () in
          let res = Expr.LVar res_lvar in
          ( a1 @ a2 @ [ Constr.Others.ptr_add ~ptr ~to_add ~res ],
            res_lvar :: (v1 @ v2),
            res ))
  | BinOp (e1, b, e2) ->
      let a1, v1, eg1 = trans_expr e1 in
      let a2, v2, eg2 = trans_expr e2 in
      (a1 @ a2, v1 @ v2, BinOp (eg1, trans_binop b, eg2))
  | UnOp (u, e) ->
      let a, v, eg = trans_expr e in
      (a, v, UnOp (trans_unop u, eg))
  | NOp (nop, el) ->
      let asrt, vs, elp = split3_expr_comp (List.map trans_expr el) in
      let gnop = trans_nop nop in
      (asrt, vs, Expr.NOp (gnop, elp))
  | LstSub (lst, start, len) ->
      let a1, v1, lst = trans_expr lst in
      let a2, v2, start = trans_expr start in
      let a3, v3, len = trans_expr len in
      (a1 @ a2 @ a3, v1 @ v2 @ v3, Expr.list_sub ~lst ~start ~size:len)

let rec trans_form : CFormula.t -> Asrt.t * Var.t list * Expr.t = function
  | True -> ([], [], Expr.true_)
  | False -> ([], [], Expr.false_)
  | Eq (ce1, ce2) ->
      let f1, v1, eg1 = trans_expr ce1 in
      let f2, v2, eg2 = trans_expr ce2 in
      (f1 @ f2, v1 @ v2, eg1 == eg2)
  | LessEq (ce1, ce2) ->
      let f1, v1, eg1 = trans_expr ce1 in
      let f2, v2, eg2 = trans_expr ce2 in
      (f1 @ f2, v1 @ v2, eg1 <= eg2)
  | Less (ce1, ce2) ->
      let f1, v1, eg1 = trans_expr ce1 in
      let f2, v2, eg2 = trans_expr ce2 in
      (f1 @ f2, v1 @ v2, eg1 < eg2)
  | IntsIn _ ->
      Fmt.failwith
        "ints_in(...) stands as a conjunct of an assertion, where it is the \
         memory's predicate <mem_defined>, and not inside a formula"
  | SetMem (ce1, ce2) ->
      let f1, v1, eg1 = trans_expr ce1 in
      let f2, v2, eg2 = trans_expr ce2 in
      (f1 @ f2, v1 @ v2, BinOp (eg1, SetMem, eg2))
  | Not fp ->
      let a, v, fpp = trans_form fp in
      (a, v, not fpp)
  | Or (f1, f2) ->
      let a1, v1, fp1 = trans_form f1 in
      let a2, v2, fp2 = trans_form f2 in
      (a1 @ a2, v1 @ v2, fp1 || fp2)
  | And (f1, f2) ->
      let a1, v1, fp1 = trans_form f1 in
      let a2, v2, fp2 = trans_form f2 in
      (a1 @ a2, v1 @ v2, fp1 && fp2)
  | Implies (f1, f2) ->
      let a1, v1, fp1 = trans_form f1 in
      let a2, v2, fp2 = trans_form f2 in
      (a1 @ a2, v1 @ v2, fp1 ==> fp2)
  | ForAll (lvts, f) ->
      let a, v, fp = trans_form f in
      (a, v, ForAll (lvts, fp))

(* The placement of [size] bytes at offset [ofs] of a block: they end below
   [2^64], since a block is smaller than [2^64] and they lie inside it, and,
   when [align] is above 1, [ofs] is a multiple of [align]. Their
   one-past-the-end pointer is then a pointer. *)
let placement ~align ~ofs ~size =
  let open Expr.Infix in
  let fit = Asrt.Pure (ofs + size < Expr.int_z (Z.shift_left Z.one 64)) in
  if Z.leq align Z.one then [ fit ]
  else [ Asrt.Pure (Expr.imod ofs (Expr.int_z align) == Expr.zero_i); fit ]

(* The offset [ptr] points at, with the placement of [size] bytes there. *)
let window_placement ~ptr ~align ~size =
  let loc = Expr.LVar (fresh_lvar ()) in
  let ofs = Expr.LVar (fresh_lvar ()) in
  Asrt.pred Internal_Predicates.ptr_get [ ptr; loc; ofs ] []
  :: placement ~align ~ofs ~size

let malloc_chunk_asrt loc beg_ofs struct_sz =
  Constr.Others.malloced ~ptr:(loc, beg_ofs) ~total_size:struct_sz

let trans_constr ?fname:_ ~(typ : CAssert.points_to_type) ann s c =
  let malloc =
    match typ with
    | Malloced -> true
    | _ -> false
  in
  let cenv = ann.cenv in
  let gen_loc_var () = Expr.LVar (fresh_lvar ()) in
  let gen_ofs_var () = Expr.LVar (fresh_lvar ()) in
  let open CConstants.VTypes in
  let cse = trans_simpl_expr in
  let tnum = types NumberType in
  let tint = types IntType in
  let tloc = types ObjectType in
  (* let mk_num n = Expr.Lit (Num (float_of_int n)) in *)
  (* let zero = mk_num 0 in *)
  let ptr_call p l o = Asrt.pred Internal_Predicates.ptr_get [ p; l; o ] [] in
  let sz = function
    | CSVal.Sint _ -> 4
    | Slong _ -> 8
    | Ssingle _ -> 4
    | Sfloat _ -> 8
    | Sptr _ | Sfunptr _ -> if Archi.ptr64 then 8 else 4
  in
  let sz x = sz x |> Z.of_int in
  let interpret_s ~typ s =
    match typ with
    | CAssert.Global ->
        (* In case it is not just a variable, we crash. It is not a handled feature yet since the permission
           for global environment is "Writable" and not "Freeable", we need to modify the generated predicates. *)
        let () =
          match c with
          | CConstructor.ConsStruct _ ->
              failwith "global structures not handled yet"
          | _ -> ()
        in
        let symb =
          match s with
          | CExpr.SExpr (String symb) -> symb
          | _ -> failwith "Impossible by parser"
        in
        let loc = Global_env.location_of_symbol symb in
        let loc = Expr.Lit (Loc loc) in
        let ofsv = Expr.int 0 in
        let level =
          match List.assoc_opt symb ann.global_levels with
          | Some level -> Expr.int_z level
          | None -> Fmt.failwith "%s is not a global variable" symb
        in
        ([ CoreP.perm ~loc ~level ], loc, ofsv)
    | _ ->
        let a_s, _, s_e = trans_expr s in
        let locv = gen_loc_var () in
        let ofsv = gen_ofs_var () in
        let pc = ptr_call s_e locv ofsv in
        (pc :: a_s, locv, ofsv)
  in
  let to_assert, locv, ofsv = interpret_s ~typ s in
  (* A [T *] points at a [T] that is aligned and inside the address space. *)
  let placement ~align ~size =
    placement ~align ~ofs:ofsv ~size:(Expr.int_z size)
  in
  let malloc_chunk siz =
    if malloc then malloc_chunk_asrt locv ofsv siz else Asrt.Emp
  in
  let mk str v = Expr.list [ Expr.string str; v ] in
  let mk_ptr l o = Expr.list [ l; o ] in
  match c with
  | CConstructor.ConsExpr (SVal (Sint v as se))
  | ConsExpr (SVal (Sfloat v as se))
  | ConsExpr (SVal (Ssingle v as se))
  | ConsExpr (SVal (Slong v as se)) ->
      let chunk, typ, asrtfn =
        match se with
        | Sint _ -> (Chunk.Mint32, int_type, tint)
        | Sfloat _ -> (Chunk.Mfloat64, float_type, tnum)
        | Ssingle _ -> (Chunk.Mfloat32, single_type, tnum)
        | Slong _ -> (Chunk.Mint64, long_type, tint)
        | _ -> failwith "Impossible"
      in
      let e = cse v in
      let sval = mk typ e in
      let siz = sz se in
      let ga = CoreP.single ~loc:locv ~ofs:ofsv ~chunk ~sval in
      let range =
        match se with
        | Sint _ -> [ range_asrt int_range e ]
        | Slong _ -> [ range_asrt long_range e ]
        | _ -> []
      in
      ([ ga; asrtfn e ] @ range @ [ malloc_chunk siz ])
      @ placement ~align:siz ~size:siz
      @ to_assert
  | ConsExpr (SVal (Sptr (sl, so))) ->
      let l = cse sl in
      let o = cse so in
      let chunk = Chunk.ptr in
      let siz = sz (Sptr (sl, so)) in
      let sval = mk_ptr l o in
      let ga = CoreP.single ~loc:locv ~ofs:ofsv ~chunk ~sval in
      [ ga; tloc l; tint o; range_asrt ptrofs_range o; malloc_chunk siz ]
      @ placement ~align:siz ~size:siz
      @ to_assert
  | ConsExpr (SVal (Sfunptr fname)) ->
      let l = Global_env.location_of_symbol fname in
      let ptr = Expr.EList [ Expr.Lit (Loc l); Expr.zero_i ] in
      let chunk = Chunk.ptr in
      let siz = sz (Sfunptr fname) in
      let ga_single = CoreP.single ~loc:locv ~ofs:ofsv ~chunk ~sval:ptr in
      [ ga_single; malloc_chunk siz ]
      @ placement ~align:siz ~size:siz
      @ to_assert
  | ConsExpr _ ->
      Fmt.failwith "Constructor %a is not handled yet" CConstructor.pp c
  | ConsStruct (sname, el) ->
      let struct_pred = pred_name_of_struct sname in
      let id = id_of_string sname in
      let comp_opt = Maps.PTree.get id cenv in
      let comp =
        match comp_opt with
        | None -> failwith (Printf.sprintf "Structure %s is undefined !" sname)
        | Some c -> c
      in
      let siz = ValueTranslation.int_of_z comp.Ctypes.co_sizeof in
      let more_asrt, _, params_fields =
        split3_expr_comp (List.map trans_expr el)
      in
      let pr =
        Asrt.pred struct_pred (locv :: ofsv :: params_fields) [] :: more_asrt
      in
      let align = ValueTranslation.int_of_z comp.Ctypes.co_alignof in
      pr @ to_assert @ [ malloc_chunk siz ] @ placement ~align ~size:siz

(* A permission level written by name, or any expression for it. *)
let trans_level (e : CExpr.t) =
  match e with
  | SExpr (PVar "Nonempty") -> ([], [], Expr.int 0)
  | SExpr (PVar "Readable") -> ([], [], Expr.int 1)
  | SExpr (PVar "Writable") -> ([], [], Expr.int 2)
  | SExpr (PVar "Freeable") -> ([], [], Expr.int 3)
  | e -> trans_expr e

(** The range of a chunk's integers: an [ints_in] fact at that range, on the
    content of an [ARRAY] at the chunk, states the array's class [{{ "int" }}].
*)
let chunk_int_range (ch : Chunk.t) =
  match ch with
  | Mint8signed -> Some (Z.of_int (-128), Z.of_int 127)
  | Mint8unsigned -> Some (Z.zero, Z.of_int 255)
  | Mint16signed -> Some (Z.of_int (-32768), Z.of_int 32767)
  | Mint16unsigned -> Some (Z.zero, Z.of_int 65535)
  | Mint32 -> Some (Z.of_string "-2147483648", Z.of_string "2147483647")
  | _ -> None

let rec star_conjuncts = function
  | CAssert.Star (a1, a2) -> star_conjuncts a1 @ star_conjuncts a2
  | a -> [ a ]

let ints_in_fact = function
  | CAssert.Pure
      (CFormula.IntsIn
         (l, CExpr.SExpr (CSimplExpr.Int lo), CExpr.SExpr (CSimplExpr.Int hi)))
    -> Some (l, lo, hi)
  | _ -> None

(** The [ints_in] facts of a star that pair with an [ARRAY] of the same star:
    the fact's list is the array's content, and its range the chunk's. Such an
    array is the array of the class [{{ "int" }}]
    ([Constr.Others.array_ptr_def]), and the fact is not stated again. *)
let paired_ints_in conjs =
  let arrays =
    List.filter_map
      (function
        | CAssert.Array { content; chunk; _ } -> Some (content, chunk)
        | _ -> None)
      conjs
  in
  List.filter_map
    (fun c ->
      match ints_in_fact c with
      | Some (l, lo, hi)
        when List.exists
               (fun (c, ch) ->
                 Stdlib.(c = l && chunk_int_range ch = Some (lo, hi)))
               arrays -> Some (l, lo, hi)
      | _ -> None)
    conjs

(** Whether the content of an [ARRAY] of [char] is written out as fragments of
    pointers, every element a pair of a location and an integer. Such an array
    is the array of the class [{{ "ptr" }}] ([Constr.Others.array_ptr_frags]). A
    C value written as an element, [int(5)], is a pair too, of its type's name
    and a number. *)
let lists_fragments (chunk : Chunk.t) (content : Expr.t) =
  let is_pair : Expr.t -> bool = function
    | EList [ Lit (String _); _ ] -> false
    | EList [ _; _ ] -> true
    | _ -> false
  in
  match (chunk, content) with
  | Mint8unsigned, EList (_ :: _ as elems) -> List.for_all is_pair elems
  | _ -> false

(** The value of a [PART], with what says that a cell of its type holds it, as a
    structure's field is stated: a pointer or [NULL], a float, or an integer in
    the type's range, the last two written with their number, from which a plan
    learns a variable that stands for the whole value. *)
let trans_part_value asrt (chunk : Chunk.t) (value : CExpr.t) : Asrt.t * Expr.t
    =
  let a, _, v = trans_expr value in
  let integer range getter typ =
    let n = Expr.LVar (fresh_lvar ()) in
    ( a @ [ Asrt.pred getter [ v; n ] []; types IntType n; range_asrt range n ],
      Expr.list [ Expr.string typ; n ] )
  in
  let int range =
    integer range Internal_Predicates.int_get CConstants.VTypes.int_type
  in
  let float getter typ =
    let n = Expr.LVar (fresh_lvar ()) in
    ( a @ [ Asrt.pred getter [ v; n ] []; types NumberType n ],
      Expr.list [ Expr.string typ; n ] )
  in
  let outside (lo, hi) n = Stdlib.(Z.lt n lo || Z.gt n hi) in
  match (chunk, value) with
  | (Mint8unsigned | Mint16unsigned | Mint32), SVal (Sint (Int n))
    when outside (Option.get (chunk_int_range chunk)) n ->
      Fmt.failwith "%a: the value is not in the range of the type named"
        CAssert.pp asrt
  | Mint64, SVal (Slong (Int n)) when outside long_range n ->
      Fmt.failwith "%a: the value is not in the range of the type named"
        CAssert.pp asrt
  | Mfloat64, SVal (Sfloat _) | Mfloat32, SVal (Ssingle _) -> (a, v)
  | Mptr, SVal (Sptr _ | Sfunptr _) | Mint32, SVal (Sint _) -> (a, v)
  | Mint64, SVal (Slong _) -> (a, v)
  | Mptr, SVal (Slong (Int z)) when Z.equal z Z.zero -> (a, v)
  | (Mint8unsigned | Mint16unsigned), SVal (Sint _) ->
      int (Option.get (chunk_int_range chunk))
  | _, (SVal _ | SExpr (Int _ | Bool _ | String _ | Loc _)) ->
      Fmt.failwith "%a: the value is not one of the type named" CAssert.pp asrt
  | Mptr, _ -> (a @ [ Asrt.pred Internal_Predicates.is_ptr_opt [ v ] [] ], v)
  | Mfloat64, _ ->
      float Internal_Predicates.float_get CConstants.VTypes.float_type
  | Mfloat32, _ ->
      float Internal_Predicates.single_get CConstants.VTypes.single_type
  | Mint64, _ ->
      integer long_range Internal_Predicates.long_get
        CConstants.VTypes.long_type
  | _, _ -> int (Option.get (chunk_int_range chunk))

let rec trans_asrt ~fname ~ann asrt =
  let conjs = star_conjuncts asrt in
  let paired = paired_ints_in conjs in
  let a =
    List.concat_map
      (fun c ->
        match ints_in_fact c with
        | Some f when List.mem f paired -> []
        | _ -> trans_atom ~fname ~ann ~paired c)
      conjs
  in
  match List.filter (fun x -> x <> Asrt.Emp) a with
  | [] -> [ Asrt.Emp ]
  | a -> a

and trans_atom ~fname ~ann ~paired asrt =
  match asrt with
  | CAssert.Star _ -> trans_asrt ~fname ~ann asrt
  | Array { ptr; chunk; size; content; malloced } ->
      let defined =
        List.exists
          (fun (l, lo, hi) ->
            Stdlib.(l = content && chunk_int_range chunk = Some (lo, hi)))
          paired
      in
      let a1, _, ptr = trans_expr ptr in
      let a2, _, size = trans_expr size in
      let a3, _, content = trans_expr content in
      let malloc_p =
        if malloced then
          let open Expr.Infix in
          let csize = Expr.int (Chunk.size chunk) in
          let total_size = size * csize in
          [ Constr.Others.malloced_abst ~ptr ~total_size ]
        else []
      in
      let elt = Chunk.size chunk in
      let window =
        let open Expr.Infix in
        window_placement ~ptr ~align:(Z.of_int elt) ~size:(size * Expr.int elt)
      in
      let array_ptr =
        if defined then Constr.Others.array_ptr_def
        else if lists_fragments chunk content then Constr.Others.array_ptr_frags
        else Constr.Others.array_ptr
      in
      a1 @ a2 @ a3
      @ [ array_ptr ~ptr ~chunk ~size ~content ]
      @ window @ malloc_p
  | Part { ptr; chunk; from; upto; value } ->
      let size = Chunk.size chunk in
      if Stdlib.(from < 0 || upto <= from || size < upto) then
        Fmt.failwith
          "%a: the value has bytes 0 to %d, and a part is one or more of them"
          CAssert.pp asrt size;
      let a1, _, ptr = trans_expr ptr in
      let a2, value = trans_part_value asrt chunk value in
      let from = Expr.int from and upto = Expr.int upto in
      (* Nothing is said of alignment: a program can keep some bytes of a value
         where the value itself could not lie, as in an array of char. *)
      a1 @ a2
      @ [ Constr.Others.part_ptr ~ptr ~chunk ~from ~upto ~value ]
      @ window_placement ~ptr ~align:Z.one ~size:Expr.Infix.(upto - from)
  | Malloced (e1, e2) ->
      let a1, _, ce1 = trans_expr e1 in
      let a2, _, ce2 = trans_expr e2 in
      a1 @ a2 @ [ Constr.Others.malloced_abst ~ptr:ce1 ~total_size:ce2 ]
  | Zeros (e1, e2) ->
      let a1, _, ce1 = trans_expr e1 in
      let a2, _, ce2 = trans_expr e2 in
      a1 @ a2
      @ [ Constr.Others.zeros_ptr_size ~ptr:ce1 ~size:ce2 ]
      @ window_placement ~ptr:ce1 ~align:Z.one ~size:ce2
  | Undefs (e1, e2) ->
      let a1, _, ce1 = trans_expr e1 in
      let a2, _, ce2 = trans_expr e2 in
      a1 @ a2
      @ [ Constr.Others.undefs_ptr_size ~ptr:ce1 ~size:ce2 ]
      @ window_placement ~ptr:ce1 ~align:Z.one ~size:ce2
  | Perm (e1, e2) ->
      let a1, _, ptr = trans_expr e1 in
      let a2, _, level = trans_level e2 in
      a1 @ a2 @ [ Constr.Others.perm ~ptr ~level ]
  | Pure (IntsIn (cl, clo, chi)) ->
      (* a fact that does not pair: the set of defined lists ([Stacks.Defined]) *)
      let a1, _, lst = trans_expr cl in
      let a2, _, lo = trans_expr clo in
      let a3, _, hi = trans_expr chi in
      a1 @ a2 @ a3 @ [ Asrt.CorePred ("mem_defined", [ lst; lo; hi ], []) ]
  | Pure f ->
      let ma, _, fp = trans_form f in
      Pure fp :: ma
  | Pred (p, c_ins, c_outs) ->
      let ap_in, _, g_ins = split3_expr_comp (List.map trans_expr c_ins) in
      let ap_out, _, g_outs = split3_expr_comp (List.map trans_expr c_outs) in
      Asrt.pred p g_ins g_outs :: (ap_in @ ap_out)
  | Emp -> [ Asrt.Emp ]
  | PointsTo { ptr = s; constr = c; typ } -> trans_constr ~fname ~typ ann s c

let rec trans_lcmd ~fname ~ann lcmd =
  let trans_lcmd = trans_lcmd ~fname ~ann in
  let trans_asrt = trans_asrt ~fname ~ann in
  let make_assert ~bindings = function
    | [] | [ Asrt.Emp ] -> []
    | a -> [ LCmd.SL (SepAssert (a, bindings)) ]
  in
  match lcmd with
  | CLCmd.Apply (pn, el) ->
      let aps, bindings, gel = split3_expr_comp (List.map trans_expr el) in
      `Normal (make_assert ~bindings aps @ [ SL (ApplyLem (pn, gel, [])) ])
  | CLCmd.Fold (pn, el) ->
      let aps, bindings, gel = split3_expr_comp (List.map trans_expr el) in
      `Normal
        (make_assert ~bindings aps
        @ [ SL (Fold (pn, List.map Option.some gel, None)) ])
  | Unfold { pred; params; bindings; recursive } ->
      let ap, vs, gel = split3_expr_comp (List.map trans_expr params) in
      `Normal
        (make_assert ~bindings:vs ap
        @ [ SL (Unfold (pred, List.map Option.some gel, bindings, recursive)) ]
        )
  | Unfold_all pred_name -> `Normal [ SL (GUnfold pred_name) ]
  | Assert (a, ex) -> `Normal [ SL (SepAssert (trans_asrt a, ex)) ]
  | Branch f ->
      let to_assert, bindings, f_gil = trans_form f in
      `Normal (make_assert ~bindings to_assert @ [ Branch f_gil ])
  | If (e, cl1, cl2) ->
      let trans_normal_lcmd lcmd =
        match trans_lcmd lcmd with
        | `Normal x -> x
        | `Invariant _ ->
            Fmt.failwith "Invariant inside if/else in logic command"
      in
      let f, vs, ge = trans_expr e in
      let gcl1 = List.concat_map trans_normal_lcmd cl1 in
      let gcl2 = List.concat_map trans_normal_lcmd cl2 in
      `Normal (make_assert ~bindings:vs f @ [ If (ge, gcl1, gcl2) ])
  | Invariant { bindings; assertion } ->
      let asrt = trans_asrt assertion in
      `Invariant (SLCmd.Invariant (asrt, bindings))
  | SymbExec -> `Normal [ SL SymbExec ]

let trans_asrt_annot da =
  let { label; existentials } = da in
  let exs, typsb =
    existentials
    |> ( List.map @@ fun (ex, topt) ->
         match topt with
         | None -> (ex, Asrt.Emp)
         | Some t -> (ex, types t (Expr.LVar ex)) )
    |> List.split
  in
  (typsb, (label, exs))

let trans_abs_pred ~filepath cl_pred =
  let CAbsPred.
        { name = pred_name; params = pred_params; ins_number; pure = pred_pure }
      =
    cl_pred
  in
  let pred_num_params = List.length pred_params in
  Pred.
    {
      pred_name;
      pred_source_path = Some filepath;
      pred_loc = None;
      pred_internal = false;
      pred_num_params;
      pred_params;
      ins_number;
      pred_definitions = [];
      pred_facts = [];
      pred_guard = None;
      pred_pure;
      pred_abstract = true;
      pred_nounfold = true;
    }

let trans_pred ~ann ~filepath cl_pred =
  let CPred.
        {
          name = pred_name;
          params = pred_params;
          definitions;
          ins_number;
          no_unfold;
          pure = pred_pure;
          facts;
        } =
    cl_pred
  in
  let pred_facts =
    match facts with
    | None -> []
    | Some f -> (
        match trans_form f with
        | [], [], e ->
            let rec split = function
              | Expr.BinOp (e1, And, e2) -> split e1 @ split e2
              | e -> [ e ]
            in
            split e
        | _ ->
            failwith
              (Fmt.str "The facts of predicate %s must be pure expressions"
                 pred_name))
  in
  let pred_num_params = List.length pred_params in
  let pred_definitions =
    List.map
      (fun (d, a) ->
        match d with
        | None -> (None, trans_asrt ~fname:pred_name ~ann a)
        | Some da ->
            let ada, gda = trans_asrt_annot da in
            (Some gda, ada @ trans_asrt ~fname:pred_name ~ann a))
      definitions
  in
  Pred.
    {
      pred_name;
      pred_source_path = Some filepath;
      pred_loc = None;
      pred_internal = false;
      pred_num_params;
      pred_params;
      ins_number;
      pred_definitions;
      pred_facts;
      pred_guard = None;
      pred_pure;
      pred_abstract = false;
      pred_nounfold = no_unfold;
    }

let add_trans_pred filepath ann cl_pred =
  { ann with preds = trans_pred ~filepath ~ann cl_pred :: ann.preds }

let add_trans_abs_pred filepath ann cl_pred =
  { ann with preds = trans_abs_pred ~filepath cl_pred :: ann.preds }

let trans_sspec ~ann fname sspecs =
  let CSpec.{ pre; posts; spec_annot } = sspecs in
  let tap, spa =
    match spec_annot with
    | None -> ([], None)
    | Some spa ->
        let a, (label, exs) = trans_asrt_annot spa in
        (a, Some (label, exs))
  in
  let ta = trans_asrt ~fname ~ann in
  let make_post p = if !Config.allocated_functions then ta p else ta p in
  Spec.
    {
      ss_pre = (tap @ ta pre, None);
      ss_posts = List.map (fun post -> (make_post post, None)) posts;
      (* FIXME: bring in variant *)
      ss_variant = None;
      ss_flag = Flag.Normal;
      ss_to_verify = true;
      ss_label = spa;
    }

let trans_lemma ~ann ~filepath lemma =
  let CLemma.{ name; params; hypothesis; conclusions; proof } = lemma in
  let trans_asrt = trans_asrt ~ann ~fname:name in
  let trans_lcmd = trans_lcmd ~ann ~fname:name in
  let make_post p = (trans_asrt p, None) in
  let lemma_hyp = (trans_asrt hypothesis, None) in
  let lemma_concs = List.map make_post conclusions in
  let lemma_proof =
    Option.map
      (List.concat_map (fun lcmd ->
           match trans_lcmd lcmd with
           | `Normal x -> x
           | `Invariant _ -> failwith "Invariant in lemma proof"))
      proof
  in
  (* TODO: Bring in variant and OX *)
  let lemma_specs =
    [ Lemma.{ lemma_hyp; lemma_concs; lemma_spec_variant = None } ]
  in
  Lemma.
    {
      lemma_name = name;
      lemma_params = params;
      lemma_source_path = Some filepath;
      lemma_existentials = [];
      lemma_internal = false;
      lemma_variant = None;
      lemma_specs;
      lemma_proof;
      lemma_location = None;
    }

let trans_spec ~ann ?(only_spec = false) cl_spec =
  let CSpec.{ fname; params; sspecs } = cl_spec in
  let result =
    Spec.
      {
        spec_name = fname;
        spec_params = params;
        spec_sspecs = List.map (trans_sspec ~ann fname) sspecs;
        spec_incomplete = false;
        spec_to_verify = Stdlib.not only_spec;
        spec_location = None;
      }
  in
  let _ =
    List.iter
      (fun (sspec : Spec.st) ->
        if sspec.ss_posts = [] then
          failwith
            ("Gillian-C: Specification without post-condition for function "
           ^ fname))
      result.spec_sspecs
  in
  result

let add_trans_spec ann cl_spec =
  { ann with specs = trans_spec ~ann cl_spec :: ann.specs }

let add_trans_only_spec ann cl_spec =
  {
    ann with
    onlyspecs = trans_spec ~ann ~only_spec:true cl_spec :: ann.onlyspecs;
  }

let add_trans_lemma filepath ann cl_lemma =
  { ann with lemmas = trans_lemma ~filepath ~ann cl_lemma :: ann.lemmas }

let trans_annots clight_prog log_prog filepath =
  let open Ctypes in
  let structs_not_annot = get_structs_not_annot clight_prog.prog_types in
  (* A global is named as the program names it: a global of file scope carries
     its file's name as a prefix, as [Gilgen.mangle_symbol] gives it. *)
  let program_name =
    let public = List.map true_name clight_prog.prog_public in
    let file = Filename.basename (Filename.chop_extension filepath) in
    fun name -> if List.mem name public then name else file ^ "__" ^ name
  in
  let global_levels =
    List.filter_map
      (fun (id, def) ->
        match def with
        | AST.Gvar v ->
            let level =
              match Globalenvs.Genv.perm_globvar v with
              | Memtype.Nonempty -> 0
              | Readable -> 1
              | Writable -> 2
              | Freeable -> 3
            in
            Some (program_name (true_name id), Z.of_int level)
        | AST.Gfun _ -> None)
      clight_prog.prog_defs
  in
  let struct_annots =
    List.fold_left
      (gen_pred_of_struct clight_prog.prog_comp_env)
      { empty with cenv = clight_prog.prog_comp_env; global_levels }
      structs_not_annot
  in
  let with_preds =
    List.fold_left (add_trans_pred filepath) struct_annots log_prog.CProg.preds
  in
  let with_abs_preds =
    List.fold_left
      (add_trans_abs_pred filepath)
      with_preds log_prog.CProg.abs_preds
  in
  let with_lemmas =
    List.fold_left (add_trans_lemma filepath) with_abs_preds log_prog.lemmas
  in
  let with_specs = List.fold_left add_trans_spec with_lemmas log_prog.specs in
  let with_only_specs =
    List.fold_left add_trans_only_spec with_specs log_prog.only_specs
  in
  let imports =
    List.map
      (fun (i, b) -> (Filename.concat (Filename.dirname filepath) i, b))
      log_prog.imports
  in
  { with_only_specs with imports }

let get_clight_fun clight_prog ident =
  let _, f =
    List.find (fun (a, _) -> Camlcoq.P.eq a ident) clight_prog.Ctypes.prog_defs
  in
  let act_f =
    match f with
    | Gfun (Internal fp) -> fp
    | _ ->
        failwith
          (Printf.sprintf "This is not a function it seems : %s"
             (true_name ident))
  in
  act_f

let bit_size = function
  | Ctypes.I8 -> 8
  | I16 -> 16
  | I32 -> 32
  | IBool -> 1

let bounds signedness bit_size =
  let bit_size_m_1 = Stdlib.( - ) bit_size 1 in
  let open Z in
  let min, max =
    match signedness with
    | Ctypes.Signed -> (neg (one lsl bit_size_m_1), (one lsl bit_size_m_1) - one)
    | Unsigned -> (zero, (one lsl bit_size) - one)
  in
  (Expr.int_z min, Expr.int_z max)

let predicate_from_triple (e, csmt, ct) =
  let pred pname = Asrt.pred pname [ e ] [] in
  let open Internal_Predicates in
  match (csmt, ct) with
  | _, Ctypes.Tpointer (Tfunction _, _) -> pred is_ptr_to_0
  | _, Ctypes.Tpointer _ -> pred is_ptr_opt
  | AST.Tint, Tint (size, signedness, _) ->
      let min, max = bounds signedness (bit_size size) in
      Asrt.pred Internal_Predicates.is_bounded_int [ e; min; max ] []
  | AST.Tlong, Tlong (signedness, _) ->
      let min, max = bounds signedness 64 in
      Asrt.pred Internal_Predicates.is_bounded_long [ e; min; max ] []
  | AST.Tsingle, _ -> pred is_single
  | AST.Tfloat, _ -> pred is_float
  | _ ->
      failwith
        (Printf.sprintf
           "Don't know how to handle the following type as a bispec function \
            parameter %s"
           (PrintAST.name_of_type csmt))

let simple_predicate_from_triple (pn, _, _) =
  Asrt.Pure (BinOp (Expr.PVar pn, Equal, Expr.LVar ("" ^ pn)))

let generate_bispec clight_prog fname ident f =
  let rec combine a b c =
    match (a, b, c) with
    | [], [], [] -> []
    | tn :: ra, csmt :: rb, (_, ct) :: rc -> (tn, csmt, ct) :: combine ra rb rc
    | _ -> failwith "unmatching number of params/types/ctypes"
  in
  let params = f.Csharpminor.fn_params in
  let sig_args = f.fn_sig.sig_args in
  let true_params = List.map true_name params in
  let clight_fun = get_clight_fun clight_prog ident in
  let cligh_params = clight_fun.Clight.fn_params in
  let mk_lvar x = Expr.LVar (Utils.Names.lvar_prefix ^ x) in
  let lvars = List.map mk_lvar true_params in
  let equalities =
    List.map
      (fun x -> Asrt.Pure (Expr.BinOp (Expr.PVar x, Equal, mk_lvar x)))
      true_params
  in
  (* Right now, triples are : (param_name, csharpminor type, c type)
     The C type will be used to discriminate long/int from pointers *)
  let triples = combine lvars sig_args cligh_params in
  let pred_list = List.map predicate_from_triple triples in
  let pre = equalities @ pred_list in
  BiSpec.
    {
      bispec_name = fname;
      bispec_params = true_params;
      bispec_pres = [ (pre, None) ];
    }

let add_bispec ann clight_prog fname ident f =
  {
    ann with
    bispecs = generate_bispec clight_prog fname ident f :: ann.bispecs;
  }
