(** Arrays of the single's values sharing one chunk ([ArrayNode.v],
    [Array_Node_Concrete]), over the full single ([UndefinedSingle]): one value
    at a chunk, or a run of at least two. A split or merge that cannot keep the
    chunk falls back to the bytes, as an array at the byte chunk, unless the
    bytes are one value again. *)

open NodeConfig

module Make (P : FragmentSingle.PAYLOAD) = struct
  module S = UndefinedSingle.Make (P)

  type node =
    | Single_node of S.value * chunk  (** [single_node] *)
    | Array_node of S.value list * chunk
        (** [array_node]: two values or more *)

  let equal_node a b =
    match (a, b) with
    | Single_node (v1, c1), Single_node (v2, c2) ->
        S.equal_value v1 v2 && Chunk.equal c1 c2
    | Array_node (vs1, c1), Array_node (vs2, c2) ->
        List.equal S.equal_value vs1 vs2 && Chunk.equal c1 c2
    | _ -> false

  let pp_node fmt = function
    | Single_node (v, ch) -> Fmt.pf fmt "(%a : %a)" (S.pp_at ch) v Chunk.pp ch
    | Array_node (vs, ch) ->
        Fmt.pf fmt "([%a] : %a)"
          (Fmt.list ~sep:(Fmt.any "; ") S.pp_value)
          vs Chunk.pp ch

  (** [node_size], in bytes *)
  let node_size : node -> int = function
    | Single_node (_, ch) -> chunk_size ch
    | Array_node (vals, ch) -> chunk_size ch * List.length vals

  (** [node_chunk] *)
  let node_chunk : node -> chunk = function
    | Single_node (_, ch) | Array_node (_, ch) -> ch

  (** [node_values] *)
  let node_values : node -> S.value list = function
    | Single_node (v, _) -> [ v ]
    | Array_node (vals, _) -> vals

  (** [values_node]: one value is a [single_node], never a one-element array. *)
  let values_node (vs : S.value list) (ch : chunk) : node =
    match vs with
    | [ v ] -> Single_node (v, ch)
    | _ -> Array_node (vs, ch)

  (** The node's bytes, each value's in turn: [cells_of] of the Rocq, whose
      cells are values at the byte chunk. *)
  let bytes_of (n : node) : S.value list =
    List.concat_map (fun v -> S.value_bytes v (node_chunk n)) (node_values n)

  (** [reconstituted_or]: [n], unless the bytes [bs] are one value again. *)
  let bytes_reconstituted_or (bs : S.value list) (n : node) : node =
    match S.bytes_reconstitute bs with
    | Some (v, ch) -> Single_node (v, ch)
    | None -> n

  let rec take n = function
    | x :: r when n > 0 -> x :: take (n - 1) r
    | _ -> []

  let rec drop n = function
    | _ :: r when n > 0 -> drop (n - 1) r
    | l -> l

  (** [arr_slice]: the [len] bytes of [n] from byte [from]. A window on element
      boundaries keeps the chunk; any other window is its bytes. *)
  let arr_slice (n : node) (from : int) (len : int) : node =
    let ch = node_chunk n in
    let w = chunk_size ch in
    let bs = take len (drop from (bytes_of n)) in
    bytes_reconstituted_or bs
      (if from mod w = 0 && len mod w = 0 then
         values_node (take (len / w) (drop (from / w) (node_values n))) ch
       else values_node bs byte_chunk)

  (** [arr_split]: the windows either side of byte [i], strictly inside a node
      of more than one byte. *)
  let arr_split (n : node) (i : int) : (node * node) option =
    let sz = node_size n in
    if sz = 1 then None
    else if i = 0 then None
    else if not (i < sz) then None
    else Some (arr_slice n 0 i, arr_slice n i (sz - i))

  (** [arr_merge]: [n1] below [n2]. The values concatenate where the chunks
      agree; otherwise both sides fall back to their bytes. *)
  let arr_merge (n1 : node) (n2 : node) : node =
    let bs = bytes_of n1 @ bytes_of n2 in
    bytes_reconstituted_or bs
      (if Chunk.equal (node_chunk n1) (node_chunk n2) then
         Array_node (node_values n1 @ node_values n2, node_chunk n1)
       else Array_node (bs, byte_chunk))

  (** The bytes as cells ([S.cell]), each value's in turn, for the tests. *)
  let cells_of (n : node) : S.cell list =
    List.concat_map (fun v -> S.single_cells v (node_chunk n)) (node_values n)
end
