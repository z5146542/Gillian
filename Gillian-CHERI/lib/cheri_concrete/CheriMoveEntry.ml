(** What a move pastes ([CheriMoveEntry.v], [Pasting]): the window that it read,
    with the tags cleared of the capabilities that it does not take whole to a
    place where one may lie. *)

open CheriMemory
open ShapedTree

let width = CheriPlaced.width

(** The remainder of an offset by the width of a capability *)
let rest a = Z.erem a width

(** [place_down], [place_up]: the nearest place for a capability at or before
    [a], and at or after it *)
let place_down a = Z.sub a (rest a)

let place_up a =
  if Z.equal (rest a) Z.zero then a else Z.add (place_down a) width

(** {1 Tags off} *)

(** [value_untag] *)
let value_untag : UndefinedSingle.value -> UndefinedSingle.value = function
  | Inner (Piece v) -> Inner (Piece (CheriTags.fragment_untag v))
  | (Inner (Inner _) | Undefined | Float _ | Float_byte _) as x -> x

(** [leaf_untag], [tnode_untag]: the same node, of the same size *)
let node_untag : TN.tnode -> TN.tnode = function
  | Owned (FromArray (Single_node (x, ch))) ->
      Owned (FromArray (Single_node (value_untag x, ch)))
  | Owned (FromArray (Array_node (xs, ch))) ->
      Owned (FromArray (Array_node (List.map value_untag xs, ch)))
  | (Owned (Compact _) | NotOwned _) as n -> n

(** [join]: two neighbours under one branch, which is not folded into a leaf. A
    node that would fold is computed at once: one that is not yet computed is
    taken for an array ([ShapedTree.merged_s]). *)
let join l r =
  let node =
    if merge_folds l r then Lazy.from_val (merged l r) else merged_s l r
  in
  Branch (node, range_lo l, range_hi r, l, r)

(** [untag_tree] *)
let rec untag_tree = function
  | Leaf (n, lo, hi) -> Leaf (node_untag n, lo, hi)
  | Branch (_, _, _, l, r) -> join (untag_tree l) (untag_tree r)

(** {1 The window that is pasted} *)

(** [piece]: the part of [w] from [lo] to [hi], as a read of it finds it *)
let piece w lo hi = Option.value (root_load_subtree (Some w) lo hi) ~default:w

(** [paste_right]: a window from a place for a capability on. The one that its
    end cuts loses its tag. *)
let paste_right w =
  let lo = range_lo w and hi = range_hi w in
  let cut = place_down hi in
  if CheriPlain.window_plain w || Z.equal cut hi then w
  else if Z.leq cut lo then untag_tree w
  else join (piece w lo cut) (untag_tree (piece w cut hi))

(** [paste_edges]: and so does the one that its start cuts *)
let paste_edges w =
  let lo = range_lo w and hi = range_hi w in
  let cut = place_up lo in
  if Z.equal cut lo then paste_right w
  else if Z.leq hi cut then untag_tree w
  else join (untag_tree (piece w lo cut)) (paste_right (piece w cut hi))

(** [pasted]: what is written at [lo] of the window [w]. With [keep], a
    capability that it holds whole keeps its tag if its new place is one for a
    capability. *)
let pasted ~keep lo w =
  if CheriPlain.window_plain w then w
  else if keep && Z.equal (rest lo) (rest (range_lo w)) then paste_edges w
  else untag_tree w
