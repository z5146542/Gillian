(** One block as Gillian-C's tree over CSE's nodes ([ShapedTree.v],
    [Shaped_Block_Tree], with [Compact_Fold]), concretely. Each function follows
    the Rocq function of its name, which cites the line of Gillian-C's
    [SHeapTree.ml] it mirrors.

    The tree keeps its shape: a read cuts leaves and keeps the node above them
    ([with_children]), a write rebuilds the path to the root with
    [of_children_s], which folds a merged node that is the unit or a run of
    zeros or of undefined. A step that does not succeed leaves the state as it
    was.

    A branch's node is the Rocq's, computed when it is first read: the merge of
    two owned children that does not fold is suspended ([merged_s]), so a store
    costs its path and not the spans of the nodes above it. Whether a merge
    folds, and whether a node is owned, are read off the children without
    computing it ([fold_shape], [owned_tree]). *)

module NC = NodeConfig

module Make (P : FragmentSingle.PAYLOAD) = struct
  module CN = CompactNode.Make (P)
  module TN = TreeNode.Make (P)
  open TN

  type tree =
    | Leaf of tnode * Z.t * Z.t
    | Branch of tnode Lazy.t * Z.t * Z.t * tree * tree
        (** A node not yet computed is the merge of two owned children that does
            not fold, so it is an owned array ([of_children_s]). *)

  (** The tree, if any, and the bound, if one is held ([BlockTree.v] [t]). *)
  type t = tree option * Z.t option

  (** The node, computed if it is not yet. *)
  let content = function
    | Leaf (n, _, _) -> n
    | Branch (n, _, _, _, _) -> Lazy.force n

  (** The node as it is held, computed or not. *)
  let node_s = function
    | Leaf (n, _, _) -> Lazy.from_val n
    | Branch (n, _, _, _, _) -> n

  let range_lo = function
    | Leaf (_, lo, _) | Branch (_, lo, _, _, _) -> lo

  let range_hi = function
    | Leaf (_, _, hi) | Branch (_, _, hi, _, _) -> hi

  let rec equal_tree a b =
    match (a, b) with
    | Leaf (n1, lo1, hi1), Leaf (n2, lo2, hi2) ->
        equal_tnode n1 n2 && Z.equal lo1 lo2 && Z.equal hi1 hi2
    | Branch (n1, lo1, hi1, l1, r1), Branch (n2, lo2, hi2, l2, r2) ->
        equal_tnode (Lazy.force n1) (Lazy.force n2)
        && Z.equal lo1 lo2 && Z.equal hi1 hi2 && equal_tree l1 l2
        && equal_tree r1 r2
    | _ -> false

  let equal (t1, b1) (t2, b2) =
    Option.equal equal_tree t1 t2 && Option.equal Z.equal b1 b2

  let rec pp_tree fmt = function
    | Leaf (n, lo, hi) ->
        Fmt.pf fmt "@[<h>[%s, %s): %a@]" (Z.to_string lo) (Z.to_string hi)
          pp_tnode n
    | Branch (n, lo, hi, l, r) ->
        Fmt.pf fmt "@[<v 2>[%s, %s): %a@,%a@,%a@]" (Z.to_string lo)
          (Z.to_string hi) pp_tnode (Lazy.force n) pp_tree l pp_tree r

  let pp fmt ((otr, obnd) : t) =
    let pp_bound fmt = function
      | Some b -> Fmt.pf fmt "bound %s" (Z.to_string b)
      | None -> Fmt.string fmt "no bound"
    in
    match otr with
    | None -> Fmt.pf fmt "%a, no tree" pp_bound obnd
    | Some tr -> Fmt.pf fmt "%a@,%a" pp_bound obnd pp_tree tr

  (** {1 The unit and the ownership test} *)

  (** [unit_node]: [NotOwned Totally] *)
  let unit_node = tunit

  (** [is_unit] *)
  let is_unit n = equal_tnode n unit_node

  (** [owned] *)
  let owned n = towned n

  (** {1 A node read without computing it} *)

  (** What [of_children_s] needs to know of a node: the unit, a run of one
      member, or neither ([Compact_Fold.folds]). *)
  type fold_shape = Unit | Run of CN.S.uniform | Other

  let shape_of_tnode = function
    | NotOwned NotOwnedTotally -> Unit
    | Owned (CN.Compact (u, _)) -> Run u
    | NotOwned NotOwnedPartially | Owned (CN.FromArray _) -> Other

  (** The shape of a held node: one not yet computed is an owned array, so
      neither. *)
  let shape_s (n : tnode Lazy.t) =
    if Lazy.is_val n then shape_of_tnode (Lazy.force n) else Other

  (** [fold_shape] *)
  let fold_shape t = shape_s (node_s t)

  (** [owned] of a held node: one not yet computed is owned. *)
  let owned_s (n : tnode Lazy.t) = (not (Lazy.is_val n)) || owned (Lazy.force n)

  (** [owned (content t)] *)
  let owned_tree t = owned_s (node_s t)

  (** [is_unit (content t)] *)
  let tree_is_unit t =
    match fold_shape t with
    | Unit -> true
    | Run _ | Other -> false

  (** [unit_leaf]: a leaf holding nothing *)
  let unit_leaf lo hi = Leaf (unit_node, lo, hi)

  (** {1 Ranges} *)

  (** [is_equal] *)
  let is_equal lo hi t = Z.equal (range_lo t) lo && Z.equal (range_hi t) hi

  (** [is_inside] *)
  let is_inside lo hi t = Z.leq (range_lo t) lo && Z.leq hi (range_hi t)

  (** [strictly_inside] *)
  let strictly_inside x lo hi = Z.lt lo x && Z.lt x hi

  (** {1 Building a parent} *)

  (** [merged]: the merge of two neighbours' nodes *)
  let merged l r =
    tmerge (content l) (range_lo l) (range_hi l) (content r) (range_hi r)

  (** [merged], suspended when both nodes are owned. With an unowned side it is
      the unit or partial ownership, decided now from the shapes, as [tmerge]
      gives it. *)
  let merged_s l r : tnode Lazy.t =
    if owned_tree l && owned_tree r then lazy (merged l r)
    else
      match (fold_shape l, fold_shape r) with
      | Unit, Unit -> Lazy.from_val tunit
      | _ -> Lazy.from_val (NotOwned NotOwnedPartially)

  (** [folds (merged l r)], read off the children: [tmerge] gives the unit only
      for two units, and [CN.arr_merge] a run only for two runs of one member.
  *)
  let merge_folds l r =
    match (fold_shape l, fold_shape r) with
    | Unit, Unit -> true
    | Run u, Run u' -> CN.S.equal_uniform u u'
    | _ -> false

  (** [with_children]: the node and the span kept, the children replaced *)
  let with_children t l r = Branch (node_s t, range_lo t, range_hi t, l, r)

  (** [of_children_s]: the children's merge, and a leaf holding it when it
      folds. A merge that folds is of units or runs, which cost nothing to
      merge; any other is suspended ([merged_s]). *)
  let of_children_s l r =
    if merge_folds l r then Leaf (merged l r, range_lo l, range_hi r)
    else Branch (merged_s l r, range_lo l, range_hi r, l, r)

  (** [rp_mode]: [with_children] for a read, [of_children_s] for a write *)
  type rp_mode = RP_keep | RP_merge

  (** [rebuild] *)
  let rebuild rp t l r =
    match rp with
    | RP_keep -> with_children t l r
    | RP_merge -> of_children_s l r

  (** [replace]: the framed window as it is for a read, replaced for a write *)
  let replace rp rn w =
    match rp with
    | RP_keep -> w
    | RP_merge -> rn w

  (** {1 The rotations' pieces} *)

  (** [extract]: the subtree at [\[lo, hi)] and what is left without it *)
  let rec extract t lo hi : (tree * tree option) option =
    if is_equal lo hi t then Some (t, None)
    else
      match t with
      | Leaf _ -> None
      | Branch (_, _, _, l, r) -> (
          if is_inside lo hi l then
            match extract l lo hi with
            | Some (ex, Some l') -> Some (ex, Some (of_children_s l' r))
            | Some (ex, None) -> Some (ex, Some r)
            | None -> None
          else
            match extract r lo hi with
            | Some (ex, Some r') -> Some (ex, Some (of_children_s l r'))
            | Some (ex, None) -> Some (ex, Some l)
            | None -> None)

  (** [add_to_the_right] *)
  let rec add_to_the_right t addition =
    match t with
    | Leaf _ -> of_children_s t addition
    | Branch (_, _, _, l, r) -> of_children_s l (add_to_the_right r addition)

  (** [add_to_the_left] *)
  let rec add_to_the_left t addition =
    match t with
    | Leaf _ -> of_children_s addition t
    | Branch (_, _, _, l, r) -> of_children_s (add_to_the_left l addition) r

  (** {1 Cutting a leaf, and growing the root} *)

  (** [split]: a leaf cut at a window strictly inside it, once when the window
      shares an end with the leaf, twice otherwise, the second piece kept above
      its own two *)
  let split t lo hi : (tree * tree) option =
    let n = content t in
    let ol = range_lo t in
    let oh = range_hi t in
    if Z.equal ol lo then
      match tsplit n ol oh hi with
      | Some (n1, n2) -> Some (Leaf (n1, ol, hi), Leaf (n2, hi, oh))
      | None -> None
    else if Z.equal oh hi then
      match tsplit n ol oh lo with
      | Some (n1, n2) -> Some (Leaf (n1, ol, lo), Leaf (n2, lo, oh))
      | None -> None
    else
      match tsplit n ol oh lo with
      | Some (n1, n2) -> (
          let full_right = Leaf (n2, lo, oh) in
          match tsplit n2 lo oh hi with
          | Some (n21, n22) ->
              Some
                ( Leaf (n1, ol, lo),
                  with_children full_right
                    (Leaf (n21, lo, hi))
                    (Leaf (n22, hi, oh)) )
          | None -> None)
      | None -> None

  (** [extend_if_needed]: unowned padding on whichever side the window leaves
      the tree, under a parent that is never folded *)
  let extend_if_needed t lo hi =
    let t_with_left =
      if Z.lt lo (range_lo t) then
        let new_left_tree = unit_leaf lo (range_lo t) in
        Branch (merged_s new_left_tree t, lo, range_hi t, new_left_tree, t)
      else t
    in
    if Z.lt (range_hi t) hi then
      let new_right_tree = unit_leaf (range_hi t) hi in
      Branch
        ( merged_s t_with_left new_right_tree,
          range_lo t_with_left,
          hi,
          t_with_left,
          new_right_tree )
    else t_with_left

  (** {1 The descent} *)

  (** [frame_inside]: the framed window as it sat in the tree, and the tree
      after. The exact window is replaced; a branch whose midpoint is strictly
      inside the window is rotated and re-entered; a window inside one child is
      framed there and the parent rebuilt; a leaf is cut and re-entered. *)
  let rec frame_inside fuel rp rn t lo hi : (tree * tree) option =
    if fuel = 0 then None
    else
      let fuel' = fuel - 1 in
      if is_equal lo hi t then Some (t, replace rp rn t)
      else
        match t with
        | Branch (_, _, _, l, r) ->
            let mid = range_hi l in
            if strictly_inside mid lo hi then
              if is_equal mid hi r then
                match frame_inside fuel' RP_keep (fun w -> w) l lo mid with
                | Some (_, l1) -> (
                    match extract l1 lo mid with
                    | Some (extracted, Some l1') ->
                        frame_inside fuel' rp rn
                          (of_children_s l1' (add_to_the_left r extracted))
                          lo hi
                    | _ -> None)
                | None -> None
              else
                match frame_inside fuel' RP_keep (fun w -> w) r mid hi with
                | Some (_, r1) -> (
                    match extract r1 mid hi with
                    | Some (extracted, Some r1') ->
                        frame_inside fuel' rp rn
                          (of_children_s (add_to_the_right l extracted) r1')
                          lo hi
                    | _ -> None)
                | None -> None
            else if is_inside lo hi l then
              match frame_inside fuel' rp rn l lo hi with
              | Some (w, l') -> Some (w, rebuild rp t l' r)
              | None -> None
            else if is_inside lo hi r then
              match frame_inside fuel' rp rn r lo hi with
              | Some (w, r') -> Some (w, rebuild rp t l r')
              | None -> None
            else None
        | Leaf _ -> (
            match split t lo hi with
            | Some (l, r) ->
                frame_inside fuel' rp rn (with_children t l r) lo hi
            | None -> None)

  (** [height] *)
  let rec height = function
    | Leaf _ -> 1
    | Branch (_, _, _, l, r) -> 1 + max (height l) (height r)

  (** [frame_fuel]: enough for every window of a well-formed tree *)
  let frame_fuel t = height t + 4

  (** [frame_range]: the root grown to the window, then the descent *)
  let frame_range rp rn t lo hi =
    let root = extend_if_needed t lo hi in
    frame_inside (frame_fuel root) rp rn root lo hi

  (** [realign]: the same tree, its nodes kept, starting at [start] *)
  let rec realign t start =
    match t with
    | Leaf (n, lo, hi) -> Leaf (n, start, Z.add start (Z.sub hi lo))
    | Branch (n, lo, hi, l, r) ->
        let l' = realign l start in
        Branch (n, start, Z.add start (Z.sub hi lo), l', realign r (range_hi l'))

  (** {1 At the root} *)

  (** [root_load]: framed with [with_children], nothing replaced. An absent tree
      owns nothing. *)
  let root_load otr lo hi : (tnode * tree option) option =
    match otr with
    | Some tr -> (
        match frame_range RP_keep (fun w -> w) tr lo hi with
        | Some (w, tr') -> Some (content w, Some tr')
        | None -> None)
    | None -> Some (unit_node, None)

  (** [store_leaf]: the leaf a store installs *)
  let store_leaf n' w = Leaf (Owned n', range_lo w, range_hi w)

  (** {1 The step} *)

  (** [out_of_bound] *)
  let out_of_bound obnd hi =
    match obnd with
    | Some bnd -> Z.lt bnd hi
    | None -> false

  (** [miss_reason]: on the bound when none is held, on the cells otherwise *)
  let miss_reason obnd : Val.t =
    match obnd with
    | None -> VString "size"
    | Some _ -> VString "cell"

  let chunk_hi o ch = Z.add o (Z.of_int (NC.chunk_size ch))

  (** [lookup_step] *)
  let lookup_step ((otr, obnd) as s : t) (o : Z.t) (str : string) :
      (Val.coutcome * t * Val.t list) option =
    match CN.S.S.chunk_of_string str with
    | None -> Some (Cout_err, s, [ VString "chunk" ])
    | Some ch -> (
        if not (P.aligned o ch) then Some (Cout_err, s, [ VString "misaligned" ])
        else if out_of_bound obnd (chunk_hi o ch) then
          Some (Cout_err, s, [ VString "outofbounds" ])
        else
          match root_load otr o (chunk_hi o ch) with
          | Some (n, otr') ->
              if owned n then
                match tload n ch with
                | Some v -> Some (Cout_ok, (otr', obnd), [ v ])
                | None -> None
              else
                Some
                  ( Cout_miss,
                    s,
                    [
                      VString "miss";
                      miss_reason obnd;
                      VString "load";
                      VNat o;
                      VString str;
                    ] )
          | None -> None)

  (** [mutate_step]: stores as it frames, and classifies on the node it framed;
      frames only to classify when the value has no encoding *)
  let mutate_step ((otr, obnd) as s : t) (o : Z.t) (v : Val.t) (str : string) :
      (Val.coutcome * t * Val.t list) option =
    match CN.S.S.chunk_of_string str with
    | None -> Some (Cout_err, s, [ VString "chunk" ])
    | Some ch -> (
        if not (P.aligned o ch) then Some (Cout_err, s, [ VString "misaligned" ])
        else if out_of_bound obnd (chunk_hi o ch) then
          Some (Cout_err, s, [ VString "outofbounds" ])
        else
          let miss =
            Some
              ( Val.Cout_miss,
                s,
                [
                  Val.VString "miss";
                  miss_reason obnd;
                  VString "store";
                  VNat o;
                  VString str;
                ] )
          in
          match (otr, CN.node_store ch v) with
          | None, _ -> miss
          | Some tr, Some n' -> (
              match
                frame_range RP_merge (store_leaf n') tr o (chunk_hi o ch)
              with
              | Some (w, tr') ->
                  if owned_tree w then Some (Cout_ok, (Some tr', obnd), [])
                  else miss
              | None -> None)
          | Some tr, None -> (
              match frame_range RP_keep (fun w -> w) tr o (chunk_hi o ch) with
              | Some (w, _) ->
                  if owned_tree w then
                    Some (Cout_err, s, [ VString "store err: encode" ])
                  else miss
              | None -> None))

  (** The block's actions ([BlockTree.v] [bt_action]) *)
  type action = Lookup | Mutate

  (** [step] *)
  let step (s : t) (a : action) (vs : Val.t list) :
      (Val.coutcome * t * Val.t list) option =
    match a with
    | Lookup -> (
        match vs with
        | [ v1; v2 ] -> (
            match (v1, v2) with
            | VNat o, VString str -> lookup_step s o str
            | _, _ -> Some (Cout_err, s, [ VString "ill-shaped args" ]))
        | _ -> Some (Cout_err, s, [ VString "lookup err: length" ]))
    | Mutate -> (
        match vs with
        | [ v1; v; v3 ] -> (
            match (v1, v3) with
            | VNat o, VString str -> mutate_step s o v str
            | _, _ -> Some (Cout_err, s, [ VString "ill-shaped args" ]))
        | _ -> Some (Cout_err, s, [ VString "mutate err: length" ]))

  (** {1 Allocation} *)

  (** [Z.to_nat] *)
  let to_nat i = if Z.lt i Z.zero then Z.zero else i

  (** [cmm_init] ([BlockTree.v]): one leaf of fresh content over the block,
      under its bound; a block of no bytes holds no tree *)
  let cmm_init (vs : Val.t list) : t option =
    match vs with
    | [ VInt i ] ->
        let n = to_nat i in
        if Z.equal n Z.zero then Some (None, Some Z.zero)
        else Some (Some (Leaf (Owned (CN.init_content n), Z.zero, n)), Some n)
    | _ -> None

  (** [TreeZeros.v] [zeros]: the window of [n] zero bytes, one leaf *)
  let zeros (n : Z.t) : tree = Leaf (Owned (CN.zeros_content n), Z.zero, n)

  (** A global's block, the port's: [cmm_init] with a run of zeros
      ([CompactNode.zeros_content]), as the port's symbolic memory allocates a
      global ([CseMemory.exec_alloc_global]). *)
  let cmm_init_zeroed (n : Z.t) : t =
    let n = to_nat n in
    if Z.equal n Z.zero then (None, Some Z.zero) else (Some (zeros n), Some n)

  (** {1 The move entry, one side at a time} *)

  (** [root_load_subtree]: the source, framed with nothing replaced *)
  let root_load_subtree otr lo hi : tree option =
    match otr with
    | Some tr -> (
        match frame_range RP_keep (fun w -> w) tr lo hi with
        | Some (w, _) -> Some w
        | None -> None)
    | None -> None

  (** [root_store_subtree]: the destination, framed with the payload realigned
      to the window, the path rebuilt by [of_children_s]; the node is the one
      held, computed or not *)
  let root_store_subtree otr lo w : (tnode Lazy.t * tree) option =
    match otr with
    | Some tr -> (
        match
          frame_range RP_merge
            (fun _ -> realign w lo)
            tr lo
            (Z.add lo (Z.sub (range_hi w) (range_lo w)))
        with
        | Some (cur, tr') -> Some (node_s cur, tr')
        | None -> None)
    | None -> None

  (** [load_subtree_step] *)
  let load_subtree_step ((otr, obnd) : t) (lo : Z.t) (hi : Z.t) :
      (Val.coutcome * tree option) option =
    if not (Z.lt lo hi) then None
    else if out_of_bound obnd hi then Some (Cout_err, None)
    else
      match root_load_subtree otr lo hi with
      | None -> Some (Cout_miss, None)
      | Some w ->
          if owned_tree w then Some (Cout_ok, Some w) else Some (Cout_miss, None)

  (** [store_subtree_step] *)
  let store_subtree_step ((otr, obnd) as s : t) (lo : Z.t) (w : tree) :
      Val.coutcome * t =
    if out_of_bound obnd (Z.add lo (Z.sub (range_hi w) (range_lo w))) then
      (Cout_err, s)
    else
      match root_store_subtree otr lo w with
      | None -> (Cout_miss, s)
      | Some (fd, tr') ->
          if owned_s fd then (Cout_ok, (Some tr', obnd)) else (Cout_miss, s)

  (** {1 The gaps a [free] that misses reports} *)

  (** [tree_pieces]: a branch partly owned is entered; any other node is one
      piece, held or not *)
  let rec tree_pieces t acc : (Z.t * Z.t * bool) list =
    match t with
    | Branch (n, _, _, l, r)
      when Lazy.is_val n
           && equal_tnode (Lazy.force n) (NotOwned NotOwnedPartially) ->
        tree_pieces l (tree_pieces r acc)
    | _ -> (range_lo t, range_hi t, owned_tree t) :: acc

  (** [free_piece] *)
  let free_piece lo hi = if Z.lt lo hi then [ (lo, hi, false) ] else []

  (** [block_pieces]: from address 0 to where the tree ends *)
  let block_pieces = function
    | Some tr -> free_piece Z.zero (range_lo tr) @ tree_pieces tr []
    | None -> []

  (** [block_end] *)
  let block_end = function
    | Some tr -> range_hi tr
    | None -> Z.zero

  (** [BlockView.v] [pieces_runs]: adjacent pieces not held, as one run *)
  let rec pieces_runs : (Z.t * Z.t * bool) list -> (Z.t * Z.t) list = function
    | [] -> []
    | (_, _, true) :: ps' -> pieces_runs ps'
    | (lo, hi, false) :: ps' -> (
        match (ps', pieces_runs ps') with
        | (_, _, false) :: _, (_, hi') :: rs -> (lo, hi') :: rs
        | _, rs -> (lo, hi) :: rs)

  (** [BlockView.v] [pieces_strip]: the pieces before the trailing unheld ones
  *)
  let rec pieces_strip : (Z.t * Z.t * bool) list -> (Z.t * Z.t * bool) list =
    function
    | [] -> []
    | p :: ps' -> (
        match (pieces_strip ps', p) with
        | [], (_, _, false) -> []
        | w, _ -> p :: w)

  (** [free_gaps] *)
  let free_gaps ((otr, obnd) : t) : (Z.t * Z.t) list =
    match obnd with
    | Some b -> pieces_runs (block_pieces otr @ free_piece (block_end otr) b)
    | None -> pieces_runs (pieces_strip (block_pieces otr))

  (** [tree_covers]: owned at the root over exactly [\[0, bnd)] *)
  let tree_covers tr bnd =
    owned_tree tr && Z.equal (range_lo tr) Z.zero && Z.equal (range_hi tr) bnd

  (** Whether the block holds a cell at [k] ([BlockView.v] [view_cell] is
      [Some]): the leaf over [k] is owned. *)
  let rec holds_cell t k =
    Z.leq (range_lo t) k
    && Z.lt k (range_hi t)
    &&
    match t with
    | Leaf (n, _, _) -> owned n
    | Branch (_, _, _, l, r) -> holds_cell l k || holds_cell r k

  (** {1 The view, for the tests} *)

  (** The cells of a tree in address order, [None] for an address with none
      ([BlockView.v] [view_cell], read off the leaves). *)
  let rec leaf_cells t : CN.cell option list =
    match t with
    | Leaf (Owned n, lo, hi) -> (
        match CN.node_cells n lo hi with
        | Some cs -> List.map Option.some cs
        | None -> List.init (Z.to_int (Z.sub hi lo)) (fun _ -> None))
    | Leaf (NotOwned _, lo, hi) ->
        List.init (Z.to_int (Z.sub hi lo)) (fun _ -> None)
    | Branch (_, _, _, l, r) -> leaf_cells l @ leaf_cells r
end
