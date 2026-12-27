(** Memory that holds no part of a capability ([CheriPlain.v]): integers, zeros
    or undefined bytes. A move that clears or refuses tags has nothing to do on
    it. A window is read off its leaves, and a run without its bytes. *)

open CheriMemory
open ShapedTree

(** [value_plain] *)
let value_plain : UndefinedSingle.value -> bool = function
  | Inner (Piece _) -> false
  | Inner (Inner _) | Undefined | Float _ | Float_byte _ -> true

(** [CheriMoveEntry.v] [values_plain] *)
let values_plain : CN.node -> bool = function
  | FromArray a -> List.for_all value_plain (CN.AN.node_values a)
  | Compact _ -> true

(** [window_plain]; [CheriMoveEntry.v] [tree_plain] *)
let rec window_plain = function
  | Leaf (Owned n, _, _) -> values_plain n
  | Leaf (NotOwned _, _, _) -> true
  | Branch (_, _, _, l, r) -> window_plain l && window_plain r
