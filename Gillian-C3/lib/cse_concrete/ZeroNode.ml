(** The compact run of zeros beside the array layer ([ZeroNode.v],
    [Zero_Node_Concrete]): [Zeros k] is [k] zero bytes, carrying only its width.
    It splits into zeros and merges with zeros without materialising anything;
    beside an array it decays to zero values at the array's chunk where that
    chunk divides it, and to zero bytes otherwise ([zeros_at]). A width is a
    [Z.t], as a block's span is. *)

module AN = ArrayNode
module S = PtrSingle

type node = FromArray of AN.node | Zeros of Z.t

let equal_node a b =
  match (a, b) with
  | FromArray x, FromArray y -> AN.equal_node x y
  | Zeros k1, Zeros k2 -> Z.equal k1 k2
  | _ -> false

let pp_node fmt = function
  | FromArray a -> AN.pp_node fmt a
  | Zeros k -> Fmt.pf fmt "ZEROS(%s)" (Z.to_string k)

(** [single_node], [array_node], lifted *)
let single_node v ch = FromArray (AN.Single_node (v, ch))

(** [to_array]: the decay of a [Zeros] to zero bytes. *)
let to_array : node -> AN.node = function
  | FromArray a -> a
  | Zeros k -> AN.zeros_node (Z.to_int k)

(** [node_size] *)
let node_size : node -> Z.t = function
  | FromArray a -> Z.of_int (AN.node_size a)
  | Zeros k -> k

(** [node_chunk] *)
let node_chunk : node -> NodeConfig.chunk = function
  | FromArray a -> AN.node_chunk a
  | Zeros _ -> NodeConfig.byte_chunk

(** [bytes_of]: what a load computes with. *)
let bytes_of : node -> S.value list = function
  | FromArray a -> AN.bytes_of a
  | Zeros k -> List.init (Z.to_int k) (fun _ -> S.zero_value)

(** [arr_split]: [AN.arr_split]'s guards on a [Zeros] too; both halves stay
    compact. *)
let arr_split (n : node) (i : Z.t) : (node * node) option =
  match n with
  | FromArray a -> (
      match AN.arr_split a (Z.to_int i) with
      | Some (a1, a2) -> Some (FromArray a1, FromArray a2)
      | None -> None)
  | Zeros k ->
      if Z.equal k Z.one then None
      else if Z.equal i Z.zero then None
      else if not (Z.lt i k) then None
      else Some (Zeros i, Zeros (Z.sub k i))

(** [zeros_at]: [k] zero bytes beside a node at chunk [c]: zero values at [c]
    where [c]'s width divides [k], zero bytes otherwise. *)
let zeros_at (c : NodeConfig.chunk) (k : Z.t) : AN.node =
  let w = Z.of_int (NodeConfig.chunk_size c) in
  if Z.equal (Z.erem k w) Z.zero then
    AN.values_node (List.init (Z.to_int (Z.div k w)) (fun _ -> S.zero_value)) c
  else AN.zeros_node (Z.to_int k)

(** [arr_merge]: two compact operands stay compact; a mixed pair decays the
    zeros at the array's chunk and merges as arrays merge. *)
let arr_merge (n1 : node) (n2 : node) : node =
  match (n1, n2) with
  | Zeros a, Zeros b -> Zeros (Z.add a b)
  | Zeros a, FromArray a2 ->
      FromArray (AN.arr_merge (zeros_at (AN.node_chunk a2) a) a2)
  | FromArray a1, Zeros b ->
      FromArray (AN.arr_merge a1 (zeros_at (AN.node_chunk a1) b))
  | FromArray a1, FromArray a2 -> FromArray (AN.arr_merge a1 a2)

(** [zeros_node]: the compact form. *)
let zeros_node (k : Z.t) : node = Zeros k

(** [cells_of] (the denotation; for the tests) *)
let cells_of : node -> S.cell list = function
  | FromArray a -> AN.cells_of a
  | Zeros k -> List.init (Z.to_int k) (fun _ -> S.CInner Z.zero)
