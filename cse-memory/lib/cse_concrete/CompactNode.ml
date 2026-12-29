(** The compact layer ([CompactNode.v], [Compact_Node_Concrete]) over the full
    single ([UndefinedSingle]) and its family of runs: an array of the single's
    values, or a run [Compact (u, k)] of [k] bytes of one member [u] of the
    family, zeros or undefined, carrying only its width. A run splits into runs
    and merges with a run of its member without materialising anything; two runs
    of different members become one byte array holding both, and beside an array
    a run decays to its member's values at the array's chunk where that chunk
    divides it, and to bytes otherwise ([uniform_at]). A merge keeps its cells.
    A width is a [Z.t], as a block's span is. *)

module Make (P : FragmentSingle.PAYLOAD) = struct
  module AN = ArrayNode.Make (P)
  module S = UndefinedSingle.Make (P)

  type node = FromArray of AN.node | Compact of S.uniform * Z.t

  let equal_node a b =
    match (a, b) with
    | FromArray x, FromArray y -> AN.equal_node x y
    | Compact (u1, k1), Compact (u2, k2) ->
        S.equal_uniform u1 u2 && Z.equal k1 k2
    | _ -> false

  let pp_node fmt = function
    | FromArray a -> AN.pp_node fmt a
    | Compact (S.UZeros, k) -> Fmt.pf fmt "ZEROS(%s)" (Z.to_string k)
    | Compact (S.UUndef, k) -> Fmt.pf fmt "UNDEF(%s)" (Z.to_string k)

  (** [uniform_array]: a run materialised, [k] copies of [u]'s value at the byte
      chunk. *)
  let uniform_array (u : S.uniform) (k : Z.t) : AN.node =
    AN.values_node
      (List.init (Z.to_int k) (fun _ -> S.uniform_value u))
      NodeConfig.byte_chunk

  (** [to_array]: the decay of a run to its bytes. *)
  let to_array : node -> AN.node = function
    | FromArray a -> a
    | Compact (u, k) -> uniform_array u k

  (** [node_width] *)
  let node_width : node -> Z.t = function
    | FromArray a -> Z.of_int (AN.node_size a)
    | Compact (_, k) -> k

  (** [node_chunk] *)
  let node_chunk : node -> NodeConfig.chunk = function
    | FromArray a -> AN.node_chunk a
    | Compact _ -> NodeConfig.byte_chunk

  (** The node's bytes, which a load computes with: [cells_of] of the Rocq. *)
  let bytes_of : node -> S.value list = function
    | FromArray a -> AN.bytes_of a
    | Compact (u, k) -> List.init (Z.to_int k) (fun _ -> S.uniform_value u)

  (** The bytes as cells ([S.cell]), for the tests *)
  let cells_of : node -> S.cell list = function
    | FromArray a -> AN.cells_of a
    | Compact (u, k) -> List.init (Z.to_int k) (fun _ -> S.uniform_cell u)

  (** [arr_split]: [AN.arr_split]'s guards on a run too; both halves stay
      compact. *)
  let arr_split (n : node) (i : Z.t) : (node * node) option =
    match n with
    | FromArray a -> (
        match AN.arr_split a (Z.to_int i) with
        | Some (a1, a2) -> Some (FromArray a1, FromArray a2)
        | None -> None)
    | Compact (u, k) ->
        if Z.equal k Z.one then None
        else if Z.equal i Z.zero then None
        else if not (Z.lt i k) then None
        else Some (Compact (u, i), Compact (u, Z.sub k i))

  (** [uniform_at]: a run of [k] bytes of [u] beside a node at chunk [c]: [u]'s
      values at [c] where [c]'s width divides [k], its bytes otherwise. *)
  let uniform_at (c : NodeConfig.chunk) (u : S.uniform) (k : Z.t) : AN.node =
    let w = Z.of_int (NodeConfig.chunk_size c) in
    if Z.equal (Z.erem k w) Z.zero then
      AN.values_node
        (List.init (Z.to_int (Z.div k w)) (fun _ -> S.uniform_value u))
        c
    else uniform_array u k

  (** [arr_merge]: two runs of one member stay one run; two runs of different
      members merge as their bytes, as Gillian-C's [SVArray.concat_knowing_size]
      materialises zeros beside undefined; a run beside an array decays at the
      array's chunk and merges as arrays merge. *)
  let arr_merge (n1 : node) (n2 : node) : node =
    match (n1, n2) with
    | Compact (u, a), Compact (u', b) ->
        if S.equal_uniform u u' then Compact (u, Z.add a b)
        else FromArray (AN.arr_merge (uniform_array u a) (uniform_array u' b))
    | Compact (u, a), FromArray a2 ->
        FromArray (AN.arr_merge (uniform_at (AN.node_chunk a2) u a) a2)
    | FromArray a1, Compact (u, b) ->
        FromArray (AN.arr_merge a1 (uniform_at (AN.node_chunk a1) u b))
    | FromArray a1, FromArray a2 -> FromArray (AN.arr_merge a1 a2)

  (** A cell: the full single's. *)
  type cell = S.cell

  let equal_cell = S.equal_cell
  let pp_cell = S.pp_cell

  (** [node_cells] over [\[lo, hi)] (the denotation; for the tests) *)
  let node_cells (n : node) (lo : Z.t) (hi : Z.t) : cell list option =
    if Z.equal (Z.sub hi lo) (node_width n) then Some (cells_of n) else None

  (** [init_content]: a fresh block is one run of the family's fresh member,
      undefined. *)
  let init_content (n : Z.t) : node = Compact (S.uniform_fresh, n)

  (** A global's content, the port's: one run of zeros, as the port's symbolic
      memory allocates a global ([CseMemory.exec_alloc_global]). *)
  let zeros_content (n : Z.t) : node = Compact (S.UZeros, n)

  (** [split]: at [i - lo] in the node *)
  let split (n : node) (lo : Z.t) (_hi : Z.t) (i : Z.t) : (node * node) option =
    arr_split n (Z.sub i lo)

  (** [merge] *)
  let merge (n1 : node) (_lo : Z.t) (_mid : Z.t) (n2 : node) (_hi : Z.t) : node
      =
    arr_merge n1 n2

  (** The port's float load: at [float32] or [float64]. The float stored at that
      chunk, whole or in pieces that are side by side again; [0.0] over content
      whose bytes are all the integer byte zero, however they were stored;
      [undefined] over anything else, a float at the other chunk, bytes of two
      floats, a pointer or a piece of one, or any undefined byte included. *)
  let float_load (n : node) (ch : NodeConfig.chunk) : Val.t =
    let float_val f =
      if Chunk.equal ch Mfloat32 then Val.VSingle f else VFloat f
    in
    match n with
    | Compact (S.UZeros, _) -> float_val 0.
    | Compact (S.UUndef, _) -> VNull
    | FromArray a -> (
        let bs = AN.bytes_of a in
        match S.bytes_float bs with
        | Some (f, c) when Chunk.equal c ch -> float_val f
        | None when List.for_all (S.equal_value S.zero_value) bs -> float_val 0.
        | _ -> VNull)

  (** [node_load]: the node's bytes, decoded by the single; at a float chunk,
      [float_load]. *)
  let node_load (n : node) (ch : NodeConfig.chunk) : Val.t option =
    if NodeConfig.is_float_chunk ch then Some (float_load n ch)
    else S.bytes_decode (bytes_of n) ch

  (** [node_store]: the single [S.encode] gives at [ch], which is total at every
      chunk the port names. *)
  let node_store (ch : NodeConfig.chunk) (v : Val.t) : node option =
    match S.encode v ch with
    | Some x -> Some (FromArray (AN.Single_node (x, ch)))
    | None -> None
end
