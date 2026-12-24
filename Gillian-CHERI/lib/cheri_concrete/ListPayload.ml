(** What the capability's node stores beside integers ([CapSingle.v]
    [Capability_Payload]): a capability at the capability's chunk, and one byte
    of it, a fragment, at the unsigned byte chunk. *)

open Cse_concrete.Val
open Cse_concrete.NodeConfig

type whole = capability

(** [CapByte v]: the byte's own value, a fragment or any other list *)
type byte = t

let equal_byte = equal
let pp_whole = pp_capability
let pp_byte = pp
let chunk = CheriConfig.cap_chunk

(** [Capability_Alignment_Config]: a multiple of the width at the capability's
    chunk, and no rule at the others *)
let aligned o ch = (not (Chunk.equal ch chunk)) || chunk_aligned o ch

let val_whole = CapValue.cap_of
let whole_val c = VCap c
let cut c i = CapValue.fragment (Z.of_int i) c
let byte_whole v = Option.map snd (CapValue.fragment_of v)

(** A byte that is no fragment, or one of an index that no byte has, repeats. *)
let shift v k =
  match CapValue.fragment_of v with
  | Some (i, c) when Z.leq Z.zero i && Z.lt i (Z.of_int (chunk_size chunk)) ->
      cut c ((Z.to_int i + k) mod chunk_size chunk)
  | _ -> v

(** NULL is stored as the integer that it is. *)
let null_stores = false

let encode_byte = function
  | VList _ as v -> Some v
  | _ -> None

let byte_read v = v
