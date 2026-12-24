(** CSE's values ([theories/Basics.v], [preval]), the part the shaped memory's
    step reads and writes, and the port's two floats.

    The step takes and gives these: an action's arguments and its outputs,
    errors' reasons included, are lists of them, as in the Rocq. [CMemory]
    crosses them to and from Gillian's literals. A block is named by its
    location ([VLoc], the map's key where the Rocq has [VNat] of a [nat] key),
    and a pointer by its location and offset ([VPtr], where the Rocq has a
    [positive] block). *)

type t =
  | VNull  (** [pVNull]: what a load of undefined bytes reads *)
  | VUndef  (** [pVUndef]: an undefined value, which no single encodes *)
  | VBool of bool
  | VNat of Z.t  (** a natural number: offsets, levels, sizes *)
  | VInt of Z.t
  | VLoc of string  (** a map key ([Infinite_Val_Embedding_Nat.val_inj]) *)
  | VPtr of string * Z.t  (** [pVPtr]: a block and an offset *)
  | VString of string
  | VList of t list
  | VSingle of float
      (** the port's float single at [float32] ([GILLIAN_PORT.md] §8) *)
  | VFloat of float  (** the port's float single at [float64] *)
[@@deriving eq]

let rec pp fmt = function
  | VNull -> Fmt.string fmt "null"
  | VUndef -> Fmt.string fmt "undef"
  | VBool b -> Fmt.bool fmt b
  | VNat n -> Fmt.pf fmt "%sn" (Z.to_string n)
  | VInt i -> Fmt.pf fmt "%si" (Z.to_string i)
  | VLoc l -> Fmt.string fmt l
  | VPtr (l, o) -> Fmt.pf fmt "(%s, %s)" l (Z.to_string o)
  | VString s -> Fmt.pf fmt "%S" s
  | VList vs -> Fmt.pf fmt "[%a]" (Fmt.list ~sep:(Fmt.any "; ") pp) vs
  | VSingle f -> Fmt.pf fmt "%gf" f
  | VFloat f -> Fmt.pf fmt "%g" f

(** An outcome ([coutcome]). *)
type coutcome = Cout_ok | Cout_err | Cout_miss [@@deriving eq, show]
