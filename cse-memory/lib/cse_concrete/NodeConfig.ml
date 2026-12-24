(** CompCert's configuration of the node chain ([CC_NodeInstantiation.v]): the
    chunks, their names, the alignment rule, the pointer chunk and the byte
    order.

    A chunk is the port's [Chunk.t]. The Rocq's six chunks are pairs
    [(signed, log2 size)] ([CC_Node_Config.chunk]): [Mint8signed] is
    [(true, 0)], [Mint8unsigned] [(false, 0)], [Mint16signed] [(true, 1)],
    [Mint16unsigned] [(false, 1)], [Mint32] [(true, 2)], [Mint64] [(true, 3)].
    The port adds the float chunks, whose value is its own ([UndefinedSingle]),
    and reads [ptr] as [Mint64], as its symbolic memory does
    ([ByteArith.norm_chunk]). *)

type chunk = Chunk.t

(** [chunk_size]: [2 ^ snd c] bytes, CompCert's [size_chunk]. *)
let chunk_size (c : chunk) : int = Chunk.size c

(** [fst c]: whether the chunk is signed. CompCert gives [Mint32] and [Mint64]
    no signedness; the configuration reads them signed. *)
let signed : chunk -> bool = function
  | Mint8signed | Mint16signed | Mint32 | Mint64 | Mptr | Mcap _ -> true
  | Mint8unsigned | Mint16unsigned | Mfloat32 | Mfloat64 -> false

(** [chunk_wf_b]: one of the six integer chunks, or a capability's, where an
    integer may be stored too. *)
let chunk_wf : chunk -> bool = function
  | Mint8signed
  | Mint8unsigned
  | Mint16signed
  | Mint16unsigned
  | Mint32
  | Mint64
  | Mcap _ -> true
  | Mfloat32 | Mfloat64 | Mptr -> false

let is_float_chunk : chunk -> bool = function
  | Mfloat32 | Mfloat64 -> true
  | _ -> false

(** [CC_Chunk_Naming_Config.chunk_of_string], with the port's three names. *)
let chunk_of_string : string -> chunk option = function
  | "int8signed" -> Some Mint8signed
  | "int8unsigned" -> Some Mint8unsigned
  | "int16signed" -> Some Mint16signed
  | "int16unsigned" -> Some Mint16unsigned
  | "int32" -> Some Mint32
  | "int64" | "ptr" -> Some Mint64
  | "float32" -> Some Mfloat32
  | "float64" -> Some Mfloat64
  | s -> Chunk.cap_of_string s

(** [CC_Alignment_Config.chunk_aligned]: the offset is a multiple of the chunk's
    size. *)
let chunk_aligned (o : Z.t) (ch : chunk) : bool =
  Z.equal (Z.erem o (Z.of_int (chunk_size ch))) Z.zero

(** [CC_Pointer_Chunk_Config.pointer_chunk]: [Mptr], [Mint64] on x86-64. *)
let pointer_chunk : chunk = Mint64

let pointer_size = chunk_size pointer_chunk

(** [Single_Node.byte_chunk]: one unsigned byte. *)
let byte_chunk : chunk = Mint8unsigned

(** [CC_Big_Endian_Config.is_big_endian]: the port's [--big-endian]. *)
let is_big_endian () = !Cse_states.ByteArith.big_endian
