(** Owned content as the tree holds it ([UndefinedNode.v],
    [Undefined_Node_Concrete]): defined content from below, a run of undefined
    bytes ([UndefTotally]), or a summary of mixed content that has lost its
    cells ([UndefMixed], Gillian-C's [Undef Partially]). A store the single
    declines is stored undefined, so a store never fails here. With the fold
    test ([Undefined_Fold]).

    The port adds its float single here ([GILLIAN_PORT.md] §8: the value at its
    chunk, undefined at any other): [Float_node (ch, f)], a [single] at
    [float32] or a [float] at [float64]. Its bytes are undefined, as Gillian-C
    reads a float at another chunk; it splits into two undefined runs, as
    Gillian-C's [Node.split] cuts a [Single]; beside anything it merges to
    [UndefMixed], which does not fold, so a float is not lost beside undefined
    bytes; and it never folds. A load at a float chunk reads the float at its
    own chunk and [0.0] over bytes that are all zero, as the port's symbolic
    [Node.load_read] does, and [undefined] over anything else. *)

module DN = DefinedNode
module ZN = ZeroNode
module S = PtrSingle

type undef_extent = UndefTotally | UndefMixed

type node =
  | FromDefined of DN.node
  | Undefined_node of undef_extent
  | Float_node of NodeConfig.chunk * float

let equal_node a b =
  match (a, b) with
  | FromDefined x, FromDefined y -> ZN.equal_node x y
  | Undefined_node e1, Undefined_node e2 -> e1 = e2
  | Float_node (c1, f1), Float_node (c2, f2) ->
      Chunk.equal c1 c2 && Float.equal f1 f2
  | _ -> false

let pp_node fmt = function
  | FromDefined n -> ZN.pp_node fmt n
  | Undefined_node UndefTotally -> Fmt.string fmt "UNDEF"
  | Undefined_node UndefMixed -> Fmt.string fmt "MIXED UNDEF"
  | Float_node (ch, f) -> Fmt.pf fmt "(%g : %a)" f Chunk.pp ch

(** [init_content]: a fresh block is undefined. *)
let init_content (_ : Z.t) : node = Undefined_node UndefTotally

(** [split] *)
let split (n : node) (lo : Z.t) (hi : Z.t) (i : Z.t) : (node * node) option =
  match n with
  | FromDefined nn -> (
      match DN.split nn lo hi i with
      | Some (n1, n2) -> Some (FromDefined n1, FromDefined n2)
      | None -> None)
  | Undefined_node UndefTotally ->
      Some (Undefined_node UndefTotally, Undefined_node UndefTotally)
  | Undefined_node UndefMixed -> None
  | Float_node _ ->
      Some (Undefined_node UndefTotally, Undefined_node UndefTotally)

(** [merge]: two nodes from below as below; two undefined runs stay one; any
    other pair is [UndefMixed]. *)
let merge (n1 : node) (lo : Z.t) (mid : Z.t) (n2 : node) (hi : Z.t) : node =
  match (n1, n2) with
  | FromDefined nn1, FromDefined nn2 -> FromDefined (DN.merge nn1 lo mid nn2 hi)
  | Undefined_node UndefTotally, Undefined_node UndefTotally ->
      Undefined_node UndefTotally
  | _, _ -> Undefined_node UndefMixed

(** The port's float load: at [float32] or [float64]. The float stored at that
    chunk; [0.0] over defined content whose bytes ([ZN.bytes_of], which
    [DN.node_load] decodes) are all the integer byte zero, however they were
    stored; [undefined] over anything else, a float at the other chunk, a
    pointer or a piece of one, or any undefined byte included. *)
let float_load (n : node) (ch : NodeConfig.chunk) : Val.t =
  let float_val f =
    if Chunk.equal ch Mfloat32 then Val.VSingle f else VFloat f
  in
  match n with
  | Float_node (c, f) when Chunk.equal c ch -> float_val f
  | FromDefined nn
    when List.for_all (S.equal_value S.zero_value) (ZN.bytes_of nn) ->
      float_val 0.
  | _ -> VNull

(** [node_load]; at a float chunk, [float_load]. *)
let node_load (n : node) (ch : NodeConfig.chunk) : Val.t option =
  if NodeConfig.is_float_chunk ch then Some (float_load n ch)
  else
    match n with
    | FromDefined nn -> DN.node_load nn ch
    | Undefined_node _ | Float_node _ -> Some VNull

(** The port's float store: a [single] at [float32], a [float] at [float64]. *)
let float_store (ch : NodeConfig.chunk) (v : Val.t) : node option =
  match (ch, v) with
  | Mfloat32, VSingle f | Mfloat64, VFloat f -> Some (Float_node (ch, f))
  | _ -> None

(** [node_store]: what the single declines is undefined; the port's float single
    first. *)
let node_store (ch : NodeConfig.chunk) (v : Val.t) : node option =
  match DN.node_store ch v with
  | Some nn -> Some (FromDefined nn)
  | None -> (
      match float_store ch v with
      | Some n -> Some n
      | None -> Some (Undefined_node UndefTotally))

(** [Undefined_Fold.folds], on owned content: zeros and undefined runs fold. *)
let folds : node -> bool = function
  | FromDefined nn -> DN.folds nn
  | Undefined_node UndefTotally -> true
  | Undefined_node UndefMixed -> false
  | Float_node _ -> false

(** A cell ([cell_ind]): the single's, or undefined. *)
type cell = CSingle of S.cell | CUndef

let equal_cell a b =
  match (a, b) with
  | CSingle x, CSingle y -> S.equal_cell x y
  | CUndef, CUndef -> true
  | _ -> false

let pp_cell fmt = function
  | CSingle c -> S.pp_cell fmt c
  | CUndef -> Fmt.string fmt "U"

(** [node_cells] over [\[lo, hi)] (the denotation; for the tests). A float's
    bytes are undefined. *)
let node_cells (n : node) (lo : Z.t) (hi : Z.t) : cell list option =
  let width = Z.to_int (Z.sub hi lo) in
  match n with
  | FromDefined nn ->
      if Z.equal (Z.sub hi lo) (ZN.node_size nn) then
        Some (List.map (fun c -> CSingle c) (ZN.cells_of nn))
      else None
  | Undefined_node UndefTotally | Float_node _ ->
      Some (List.init width (fun _ -> CUndef))
  | Undefined_node UndefMixed -> None
