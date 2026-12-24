(** The configuration of the capability stack ([CheriConfig.v]): how wide a
    capability is in memory, and the names of the chunks. *)

(** A capability's width in bytes ([Cap_Width]): 16 times a power of two *)
let cap_width = 16

(** [Cheri_Cap_Chunk_Config.pointer_chunk] *)
let cap_chunk : Chunk.t = Mcap cap_width

(** [Cheri_Chunk_Naming_Config.chunk_of_string]: CompCert's six integer chunks
    and the capability's. The library's other chunks, a pointer's, the floats'
    and a capability's of another width, are none of this stack's. *)
let chunk_of_string str : Chunk.t option =
  match str with
  | "int8signed" -> Some Mint8signed
  | "int8unsigned" -> Some Mint8unsigned
  | "int16signed" -> Some Mint16signed
  | "int16unsigned" -> Some Mint16unsigned
  | "int32" -> Some Mint32
  | "int64" -> Some Mint64
  | _ when String.equal str (Chunk.to_string cap_chunk) -> Some cap_chunk
  | _ -> None

(** [Ptrofs.modulus]: offsets and sizes are taken modulo 2^64 below *)
let modulus = Z.shift_left Z.one 64

(** NULL's block in a program. No block of the memory has this name. *)
let null_block = "$lnull"
