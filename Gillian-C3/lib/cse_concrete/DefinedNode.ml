(** Defined content ([DefinedNode.v], [Defined_Node_Concrete]): the zero layer's
    node, with the split, merge, load and store the tree calls. A store builds
    the single [PtrSingle.encode] gives, and nothing else; what the single
    declines is the undefined layer's to store. *)

module ZN = ZeroNode
module S = PtrSingle

type node = ZN.node

(** [init_content]: a run of zeros. The undefined layer's [init_content] is the
    one a fresh block takes; this one is the content of a global
    ([ShapedTree.cmm_init_zeroed]). *)
let init_content (n : Z.t) : node = ZN.zeros_node n

(** [split]: at [i - lo] in the node *)
let split (n : node) (lo : Z.t) (_hi : Z.t) (i : Z.t) : (node * node) option =
  ZN.arr_split n (Z.sub i lo)

(** [merge] *)
let merge (n1 : node) (_lo : Z.t) (_mid : Z.t) (n2 : node) (_hi : Z.t) : node =
  ZN.arr_merge n1 n2

(** [node_load]: the node's bytes, decoded by the single. *)
let node_load (n : node) (ch : NodeConfig.chunk) : Val.t option =
  S.bytes_decode (ZN.bytes_of n) ch

(** [node_store] *)
let node_store (ch : NodeConfig.chunk) (v : Val.t) : node option =
  match S.encode v ch with
  | Some x -> Some (ZN.single_node x ch)
  | None -> None

(** [Defined_Fold.folds], on owned content: a run of zeros folds. *)
let folds : node -> bool = function
  | ZN.Zeros _ -> true
  | ZN.FromArray _ -> false
