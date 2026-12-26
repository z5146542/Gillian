(** What a node stores beside integers and floats: the payload of CSE's
    [Fragment_Single] ([bot_theories/FragmentSingle.v]). A pointer is one.

    A payload is stored whole at a chunk of its own. Each byte of a whole one is
    a fragment of it, which is a value at the unsigned byte chunk, and a
    complete run of one payload's fragments in order is that payload again. *)

open Gil_syntax
open Monadic
module SVal = MonadicSVal
module A = ByteArith

(** What a store writes: a value, a number's or a whole payload's, or one byte
    of a payload. *)
type 'frag stored = Value of SVal.t | Fragment of 'frag

(** [Payload] and [Pointer_Chunk_Config]. An expression here is a raw element,
    as an array's list holds it. *)
module type PAYLOAD = sig
  (** The chunk a whole one is stored at, as [ByteArith.norm_chunk] gives it. A
      whole one has as many fragments as the chunk has bytes. *)
  val chunk : Chunk.t

  (** Whether an access at the offset is aligned for the chunk
      ([Alignment_Config.schunk_aligned]) *)
  val aligned : Expr.t -> Chunk.t -> Expr.t

  (** Whether a program stores and loads one byte of a whole one, or what else
      its type allows there, as a value at the byte chunk ([byte_stores]). Where
      it does not, such a store writes undefined bytes and such a load reads
      undefined. *)
  val byte_stores : bool

  (** Whether a cut inside a whole one leaves two slices of it, as CSE's does
      ([CheriSymbolicBlockChecks.v] [cap_cut]), or its bytes, the values of its
      fragments on either side. *)
  val slices : bool

  (** One byte of a whole one ([pbyte]). *)
  type frag

  (** What a store of a GIL value at the chunk writes: a number's value, or what
      this payload stores there ([store_outer]). [None] where it is neither. *)
  val of_gil_expr : Chunk.t -> Expr.t -> frag stored option Delayed.t

  (** The raw element of a whole one's value, as Gillian-C's [SVArray.singleton]
      writes it, and the value of a raw element that [is_visible]. The first
      fails on any other value. *)
  val raw_of_sval : SVal.t -> Expr.t

  val sval_of_raw : Expr.t -> SVal.t

  (** Whether an element is visibly a whole one or a fragment's value. *)
  val is_visible : Expr.t -> bool

  (** What an element at the chunk that is neither undefined nor an integer is
      learned to be, a whole one or a fragment's value ([elem_ty]): facts, and
      types of variables. *)
  val learned : Chunk.t -> Expr.t -> Expr.t list * (string * Type.t) list

  (** Fragment [i] of a whole one ([cut]). *)
  val cut : Expr.t -> int -> frag

  (** The value of a fragment at the byte chunk ([byte_val]), and the fragment a
      value there is ([val_byte]). *)
  val frag_value : frag -> Expr.t

  val frag_of_value : Expr.t -> frag

  (** The facts that make an element a specification writes out at the byte
      chunk a fragment's value; [None] where it does not have the form of one,
      and for every element where no specification writes this payload's
      fragments out. *)
  val written_fragment : Expr.t -> Expr.t list option

  (** The whole one that the fragments, not none, are in order ([srun]), and the
      conditions under which they are, those that hold visibly left out. *)
  val join : frag list -> Expr.t * Expr.t list
end

(** A pointer, [{{ loc, ofs }}], at the 64-bit chunk ([PtrSingle.v]
    [Pointer_Payload]; [CC_Pointer_Chunk_Config]). *)
module Pointer = struct
  let chunk = Chunk.Mint64
  let aligned = A.aligned
  let byte_stores = false
  let slices = false

  let learned _ : Expr.t -> _ = function
    | LVar x -> ([], [ (x, Type.ListType) ])
    | e -> ([ SVal.Patterns.obj e ], [])

  let is_visible : Expr.t -> bool = function
    | EList [ (ALoc _ | Lit (Loc _)); _ ] | Lit (LList [ Loc _; Int _ ]) -> true
    | _ -> false

  (** A pointer and an index *)
  type frag = Expr.t * Expr.t

  let of_gil_expr _ v : frag stored option Delayed.t =
    Delayed.map (SVal.of_gil_expr v) (Option.map (fun v -> Value v))

  let raw_of_sval : SVal.t -> Expr.t = function
    | Sptr (l, o) -> EList [ Expr.loc_from_loc_name l; o ]
    | Scap _ ->
        invalid_arg "FragmentSingle.Pointer: a capability in a pointer's place"
    | SUndefined | SVint _ | SVlong _ | SVfloat _ | SVsingle _ ->
        invalid_arg "FragmentSingle.Pointer: not a pointer's value"

  let cut p i : frag = (p, Expr.int i)

  (** The location and offset of a pointer value [{{ loc, ofs }}]. *)
  let ptr_parts (p : Expr.t) : Expr.t * Expr.t =
    match p with
    | EList [ l; o ] -> (l, o)
    | Lit (LList [ l; o ]) -> (Lit l, Lit o)
    | _ -> (Expr.list_nth p 0, Expr.list_nth p 1)

  let z8 = Z.of_int (A.size chunk)

  (** Fragment [i] of the pointer [p], as the pointer value whose offset packs
      the index: [{{ loc, ofs * 8 + i }}] ([Ptr_Single.frag_val], symbolically
      [sfrag_val]). *)
  let frag_value ((p, i) : frag) : Expr.t =
    let l, o = ptr_parts p in
    EList [ l; Expr.Infix.((o * Expr.int_z z8) + i) ]

  (** The pointer and the index a fragment value encodes
      ([Ptr_Single.sfrag_ptr], [sfrag_idx]): division and remainder of its
      offset by 8, read off the form [frag_value] builds where possible. *)
  let frag_of_value (f : Expr.t) : frag =
    let l, o = ptr_parts f in
    let is8 z = Z.equal z z8 in
    match o with
    | Lit (Int z) ->
        (EList [ l; Expr.int_z (Z.fdiv z z8) ], Expr.int_z (Z.erem z z8))
    | BinOp (x, ITimes, Lit (Int k)) when is8 k -> (EList [ l; x ], Expr.zero_i)
    | BinOp (BinOp (x, ITimes, Lit (Int k)), IPlus, Lit (Int i))
      when is8 k && Z.leq Z.zero i && Z.lt i z8 -> (EList [ l; x ], Expr.int_z i)
    | _ ->
        let r = A.fmod o z8 in
        (EList [ l; BinOp (Expr.Infix.(o - r), IDiv, Expr.int_z z8) ], r)

  (** A pair of a location and an integer: at any integer it is some pointer's
      fragment ([frag_of_value]). *)
  let written_fragment : Expr.t -> Expr.t list option =
    let typed ty : Expr.t -> Expr.t list option = function
      | Lit l when Type.equal (Literal.type_of l) ty -> Some []
      | ALoc _ when Type.equal ObjectType ty -> Some []
      | Lit _ | ALoc _ | EList _ | ESet _ -> None
      | e -> Some [ Expr.Infix.(Expr.typeof e == Expr.type_ ty) ]
    in
    function
    | Lit (LList [ Loc _; Int _ ]) -> Some []
    | EList [ l; o ] -> (
        match (typed ObjectType l, typed IntType o) with
        | Some a, Some b -> Some (a @ b)
        | _ -> None)
    | _ -> None

  let sval_of_raw (e : Expr.t) : SVal.t =
    match ptr_parts e with
    | (ALoc l | Lit (Loc l)), o -> Sptr (l, o)
    | _ -> invalid_arg "FragmentSingle.Pointer: not a syntactic pointer"

  let join (fs : frag list) : Expr.t * Expr.t list =
    let p0 = fst (List.hd fs) in
    ( p0,
      List.concat
        (List.mapi
           (fun j (p, i) ->
             List.filter
               (fun c -> not (Expr.equal c Expr.true_))
               Expr.Infix.[ p == p0; i == Expr.int j ])
           fs) )
end
