(** The node a block tree holds ([TreeNode.v], [tnode]): not owned, totally or
    partially, or owned content ([UndefinedNode.node]). *)

module UN = UndefinedNode

type not_owned_extent = NotOwnedTotally | NotOwnedPartially
type tnode = NotOwned of not_owned_extent | Owned of UN.node

let equal_tnode a b =
  match (a, b) with
  | NotOwned e1, NotOwned e2 -> e1 = e2
  | Owned x, Owned y -> UN.equal_node x y
  | _ -> false

let pp_tnode fmt = function
  | NotOwned NotOwnedTotally -> Fmt.string fmt "NOT OWNED"
  | NotOwned NotOwnedPartially -> Fmt.string fmt "PARTIALLY OWNED"
  | Owned n -> UN.pp_node fmt n

(** [tunit] *)
let tunit = NotOwned NotOwnedTotally

(** [towned] *)
let towned = function
  | Owned _ -> true
  | NotOwned _ -> false

(** [tmerge] at [UN.merge] ([BlockTree.v] [tmerge]) *)
let tmerge (n1 : tnode) (lo : Z.t) (mid : Z.t) (n2 : tnode) (hi : Z.t) : tnode =
  match (n1, n2) with
  | NotOwned NotOwnedTotally, NotOwned NotOwnedTotally ->
      NotOwned NotOwnedTotally
  | NotOwned _, _ | _, NotOwned _ -> NotOwned NotOwnedPartially
  | Owned a1, Owned a2 -> Owned (UN.merge a1 lo mid a2 hi)

(** [tsplit] at [UN.split] ([BlockTree.v] [tsplit]) *)
let tsplit (n : tnode) (lo : Z.t) (hi : Z.t) (i : Z.t) : (tnode * tnode) option
    =
  match n with
  | NotOwned NotOwnedTotally -> Some (tunit, tunit)
  | NotOwned NotOwnedPartially -> None
  | Owned a -> (
      match UN.split a lo hi i with
      | Some (a1, a2) -> Some (Owned a1, Owned a2)
      | None -> None)

(** [tload] at [UN.node_load] ([BlockTree.v] [tload]) *)
let tload (n : tnode) (ch : NodeConfig.chunk) : Val.t option =
  match n with
  | Owned a -> UN.node_load a ch
  | NotOwned _ -> None

(** [Undefined_Fold.folds]: the unit folds, partial ownership does not, owned
    content as [UN.folds]. *)
let folds : tnode -> bool = function
  | NotOwned NotOwnedTotally -> true
  | NotOwned NotOwnedPartially -> false
  | Owned a -> UN.folds a
