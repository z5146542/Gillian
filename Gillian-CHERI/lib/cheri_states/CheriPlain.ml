(** Memory without a tag ([CheriPlain.v]): none of its values can be a
    capability or a byte of one. The form of a node says so, and nothing is
    asked of the path. *)

open Gil_syntax
open CheriNode

(** [chunk_plain]: at the other chunks a value is a number or undefined. *)
let chunk_plain ch = not (holds_pointers ch)

let elem_plain e =
  match syntactic_kind e with
  | Some (KInt | KFloat | KUndef) -> true
  | Some KPtr | None -> false

let rec list_plain : Expr.t -> bool = function
  | EList l -> List.for_all elem_plain l
  | Lit (LList l) -> List.for_all (fun v -> elem_plain (Expr.Lit v)) l
  | NOp (LstCat, parts) -> List.for_all list_plain parts
  | BinOp (e, LstRepeat, _) -> elem_plain e
  | LstSub (l, _, _) -> list_plain l
  | _ -> false

(** [array_plain], [node_plain] *)
let rec node_plain : CheriNode.t -> bool = function
  | Zeros | Undef -> true
  | Single { value = Scap _; _ } -> false
  | Single _ -> true
  | Array { chunk; values; ranged; _ } ->
      ranged || chunk_plain chunk || list_plain values
  | Sliced { chunk; elem; _ } -> chunk_plain chunk || elem_plain elem
  | Merged { left; right; _ } -> node_plain left && node_plain right

(** [window_plain] *)
let rec window_plain (w : CheriTree.tree) =
  match (w.children, w.node) with
  | Some (l, r), _ -> window_plain l && window_plain r
  | None, Owned n -> node_plain n
  | None, NotOwned _ -> true
