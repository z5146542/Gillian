(** A block of the capability's node in which every set tag is in its place
    ([CheriPlaced.v]): a store at the byte chunk of a list that is no fragment
    in its place is an error, before the block's own. A move is not asked. *)

open Cse_concrete.Val

let width = Z.of_int CheriConfig.cap_width

(** [placed_at]: the byte at [k] may be the fragment [i] of [c]. *)
let placed_at k i (c : capability) =
  Z.leq Z.zero i && Z.lt i width && ((not c.tag) || Z.equal (Z.erem k width) i)

(** [byte_placed] *)
let byte_placed k v =
  match (CapValue.fragment_of v, v) with
  | Some (i, c), _ -> placed_at k i c
  | None, VList _ -> false
  | None, _ -> true

module Make (B : Cse_concrete.ShapedMemory.BLOCK) = struct
  include B

  (** [placed_step_sem] *)
  let step s (a : action) vs =
    match (a, vs) with
    | Mutate, [ VNat o; v; VString str ]
      when CheriConfig.chunk_of_string str = Some Chunk.Mint8unsigned
           && not (byte_placed o v) ->
        Some (Cout_err, s, [ VString "misplaced" ])
    | _ -> B.step s a vs
end
