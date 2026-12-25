(** The instance's concrete memory: CSE's whole memory over the shaped tree
    ([Cse_concrete.ShapedMemory], following [bot_theories/ShapedMemory.v]), as
    Gillian's concrete memory, with the global environment beside it as
    Gillian-C's concrete memory holds one.

    The actions are those the instance's runtime and compiler call
    ([runtime/*.gil], [gilgen.ml]). Each is crossed to the shaped memory's step:
    the arguments from Gillian-C's runtime's order and literals to the memory's
    own (CSE's values, [Val.t]), and the outputs back. A pointer passed as a
    location and an offset is one [VPtr], which the memory's pointer boundary
    takes apart again; an integer of either type ([int], [long]) is CSE's one
    integer; a load reads an integer back as a [long] at [int64] and as an [int]
    at any other chunk; [undefined] stores undefined bytes, and a load of
    undefined bytes reads [undefined]; a null pointer is the integer 0, as
    Gillian-C writes it.

    An action that does not succeed is an error of the program, carrying the
    memory's outcome (an error, or a miss, which in a whole memory is an error
    too) and its outputs, as the memory gives them. *)

open Gillian.Concrete
module Literal = Gillian.Gil_syntax.Literal
module SM = Cse_concrete.PointerMemory.ShapedMemory
module NC = Cse_concrete.NodeConfig
module V = Cse_concrete.Val
module Answer = Cse_concrete.Answer

type init_data = Global_env.t
type vt = Values.t
type st = Subst.t
type err_t = Answer.err_t [@@deriving yojson]

let pp_err_t = Answer.pp_err_t
let show_err_t = Answer.show_err_t
let pp_err = pp_err_t

type t = { mem : SM.t; genv : Global_env.t }
type action_ret = (t * vt list, err_t) result

(** Function blocks under [--allocated-functions], as the symbolic memory makes
    them ([CseMemory.empty]). *)
let init genv =
  let mem =
    if not !Config.allocated_functions then SM.initial
    else
      String_map.fold
        (fun loc def acc ->
          match def with
          | Global_env.FunDef _ -> SM.Map.function_block loc acc
          | Global_env.GlobVar _ -> acc)
        genv SM.initial
  in
  { mem; genv }

let copy x = x
let pp fmt h = Fmt.pf fmt "@[%a@]" SM.pp h.mem

(** {1 Values} *)

(** A stored value, inward. *)
let value_of_lit : Literal.t -> V.t = function
  | LList [ String ("int" | "long"); Int n ] -> VInt n
  | LList [ Loc l; Int o ] -> VPtr (l, o)
  | LList [ String "single"; Num f ] -> VSingle f
  | LList [ String "float"; Num f ] -> VFloat f
  | _ -> VUndef

(** A pointer passed as a location and an offset; anything else is no pointer,
    which the memory's boundary refuses. *)
let ptr_of_lits (loc : Literal.t) (ofs : Literal.t) : V.t =
  match (loc, ofs) with
  | Loc l, Int o -> VPtr (l, o)
  | _ -> VUndef

let int_of_lit : Literal.t -> V.t = function
  | Int n -> VInt n
  | _ -> VUndef

let string_of_lit : Literal.t -> V.t = function
  | String s -> VString s
  | _ -> VUndef

(** A permission's name as the level [dropperm] takes ([ValueTranslation.v]
    [level_of_perm]); anything else is passed on for it to refuse. *)
let level_of_lit : Literal.t -> V.t = function
  | String "Nonempty" -> VNat (Z.of_int SM.Perm.lvl_nonempty)
  | String "Readable" -> VNat (Z.of_int SM.Perm.lvl_readable)
  | String "Writable" -> VNat (Z.of_int SM.Perm.lvl_writable)
  | String "Freeable" -> VNat (Z.of_int SM.Perm.lvl_freeable)
  | String s -> VString s
  | _ -> VUndef

(* C3's memory is at pointers and gives no capability. *)
let no_cap (_ : V.capability) : Literal.t = failwith "CMemory: a capability"
let lit_of_val = Answer.lit_of_val ~cap:no_cap

(** What a load read at [chunk], as Gillian-C's value. *)
let lit_of_read (chunk : Literal.t) : V.t -> Literal.t = function
  | VInt i ->
      let ty =
        match chunk with
        | String s when NC.chunk_of_string s = Some Mint64 -> "long"
        | _ -> "int"
      in
      LList [ String ty; Int i ]
  | VNull -> Undefined
  | v -> lit_of_val v

(** {1 Actions} *)

let answer name heap ~(outs : V.t list -> Literal.t list) step : action_ret =
  Answer.of_step ~cap:no_cap name step
  |> Result.map (fun (mem, vs) -> ({ heap with mem }, outs vs))

(** The memory's step, with its outputs on success turned by [outs]. *)
let run name heap action args ~outs =
  answer name heap ~outs (SM.step heap.mem action args)

let no_outs (_ : V.t list) : Literal.t list = []

let bad_call name args =
  Fmt.failwith "CMemory: wrong call to %s: %a" name (Fmt.Dump.list Literal.pp)
    args

let execute_action (name : string) (heap : t) (args : vt list) : action_ret =
  match (name, args) with
  | "mem_alloc", [ low; high ] -> (
      match low with
      | Int z when Z.equal z Z.zero ->
          run name heap SM.alloc
            [ int_of_lit high ]
            ~outs:(function
              | [ VPtr (l, _) ] -> [ Loc l ]
              | vs -> List.map lit_of_val vs)
      | _ ->
          Error
            {
              action = name;
              outcome = "error";
              outs = [ String "alloc err: a block starts at 0"; low ];
            })
  | "mem_allocglobal", [ Loc l; size ] -> (
      match size with
      | Int n ->
          answer name heap ~outs:no_outs (SM.Map.alloc_global l n heap.mem)
      | _ -> bad_call name args)
  | "mem_load", [ chunk; loc; ofs ] ->
      run name heap SM.load
        [ ptr_of_lits loc ofs; string_of_lit chunk ]
        ~outs:(List.map (lit_of_read chunk))
  | "mem_store", [ chunk; loc; ofs; v ] ->
      run name heap SM.store
        [ ptr_of_lits loc ofs; value_of_lit v; string_of_lit chunk ]
        ~outs:no_outs
  | "mem_free", [ loc ] ->
      run name heap SM.free [ ptr_of_lits loc (Int Z.zero) ] ~outs:no_outs
  | "mem_dropperm", [ loc; perm ] ->
      run name heap SM.drop_perm
        [ ptr_of_lits loc (Int Z.zero); level_of_lit perm ]
        ~outs:no_outs
  | ("mem_validpointer" | "mem_weakvalidpointer"), [ loc; ofs ] ->
      let weak = String.equal name "mem_weakvalidpointer" in
      run name heap SM.valid_pointer
        [ ptr_of_lits loc ofs; VBool weak ]
        ~outs:(List.map lit_of_val)
  | "mem_move", [ dloc; dofs; sloc; sofs; size ] ->
      run name heap SM.move
        [ ptr_of_lits dloc dofs; ptr_of_lits sloc sofs; int_of_lit size ]
        ~outs:no_outs
  | "mem_store_zeros", [ loc; ofs; size ] ->
      run name heap SM.store_zeros
        [ ptr_of_lits loc ofs; int_of_lit size ]
        ~outs:no_outs
  | "genv_getdef", [ Loc loc ] -> (
      match Global_env.find_def heap.genv loc with
      | Some def -> Ok (heap, [ Loc loc; Global_env.serialize_def def ])
      | None ->
          Error
            {
              action = name;
              outcome = "error";
              outs = [ String "genv: no definition"; Loc loc ];
            })
  | ( ( "mem_alloc"
      | "mem_allocglobal"
      | "mem_load"
      | "mem_store"
      | "mem_free"
      | "mem_dropperm"
      | "mem_validpointer"
      | "mem_weakvalidpointer"
      | "mem_move"
      | "mem_store_zeros"
      | "genv_getdef" ),
      _ ) -> bad_call name args
  | _ -> Fmt.failwith "Action not found: %s" name
