(** What a move stores ([CheriMoveEntry.v], [Clear_Window]): the window that it
    read, with the tags cleared of the capabilities that it does not take whole
    to a place where one may lie. *)

open Gil_syntax
open Monadic
open CheriTree
module DR = Delayed_result
module A = Cse_states.ByteArith
module Fast = Cse_states.Fast.Delayed
open DR.Syntax

let width = CheriConfig.cap_width

(** The remainder of an offset by the width of a capability *)
let rest e = A.fmod_nonneg e (Z.of_int width)

(** [saligned] *)
let is_place e = Expr.Infix.(rest e == Expr.zero_i)

(** [splace_down], [splace_up]: the last place for a capability at or before
    [e], and the first one after [e], which is none *)
let place_down e = Expr.Infix.(e - rest e)

let next_place e = Expr.Infix.(e + (Expr.int width - rest e))

(** {1 Tags off} *)

(** [selem_untag], for an element of an array at the chunk: one that may be a
    capability, or a byte of one, and may be neither has a branch for each. *)
let elem_untag ch e : Expr.t Delayed.t =
  Delayed.map (CheriNode.elem_kind ch e) (function
    | KPtr when CheriNode.is_pointer_chunk ch -> CapValue.untag e
    | KPtr -> CapValue.fragment_untag e
    | KInt | KFloat | KUndef -> e)

(** [node_untag], of a node that is [w] bytes wide. An array that may hold
    capabilities and whose length is not known has no expression for its
    elements with their tags off. *)
let rec node_untag (n : CheriNode.t) ~w : (CheriNode.t, string) DR.t =
  let elem ch e = Delayed.map (elem_untag ch e) Result.ok in
  if CheriPlain.node_plain n then DR.ok n
  else
    match n with
    | Single { chunk; value = Scap c } ->
        DR.ok (CheriNode.Single { chunk; value = Scap (CapValue.untag c) })
    | Zeros | Undef | Single _ -> DR.ok n
    | Sliced { chunk; elem = e; from; len } ->
        let++ elem = elem chunk e in
        CheriNode.Sliced { chunk; elem; from; len }
    | Merged { left; lwidth; right } ->
        let** left = node_untag left ~w:lwidth in
        let++ right = node_untag right ~w:Expr.Infix.(w - lwidth) in
        CheriNode.Merged { left; lwidth; right }
    | Array { chunk; values; _ } -> (
        let open Delayed.Syntax in
        let* count = Delayed.reduce (CheriNode.count_of w (A.size chunk)) in
        match A.lit_int_opt count with
        | None ->
            DR.error "a move that clears the tags of an array of unknown length"
        | Some k ->
            let+ es =
              Delayed.all
                (List.init k (fun i ->
                     elem_untag chunk (CheriNode.nth values i)))
            in
            Ok (CheriNode.arr_node ~ranged:false chunk (EList es) count))

(** [sjoin]: two neighbours under one branch, which is not folded into a leaf *)
let join left right = Delayed.map (branch_no_fold ~left ~right) Result.ok

(** [suntag_tree] *)
let rec untag_tree (w : tree) : (tree, string) DR.t =
  if CheriPlain.window_plain w then DR.ok w
  else
    match (w.children, w.node) with
    | Some (l, r), _ ->
        let** l = untag_tree l in
        let** r = untag_tree r in
        join l r
    | None, Owned n ->
        let lo, hi = w.span in
        let++ n = node_untag n ~w:Expr.Infix.(hi - lo) in
        leaf (Owned n) w.span
    | None, NotOwned _ -> DR.ok w

(** {1 The window that is stored} *)

(** The part of [w] from [lo] to [hi], as a read of it finds it *)
let piece w ~lo ~hi : (tree, string) DR.t =
  DR.map_error (load_subtree { bound = None; root = Some w } ~lo ~hi) show_err_t

(** [sclear_right]: a window from a place for a capability on. The one that its
    end cuts loses its tag. *)
let clear_right (w : tree) =
  let lo, hi = w.span in
  if CheriPlain.window_plain w then DR.ok w
  else
    Fast.branch_on (is_place hi)
      ~then_:(fun () -> DR.ok w)
      ~else_:(fun () ->
        let cut = place_down hi in
        Fast.branch_on
          Expr.Infix.(cut <= lo)
          ~then_:(fun () -> untag_tree w)
          ~else_:(fun () ->
            let** l = piece w ~lo ~hi:cut in
            let** r = piece w ~lo:cut ~hi in
            let** r = untag_tree r in
            join l r))

(** [sclear_edges]: and so does the one that its start cuts *)
let clear_edges (w : tree) =
  let lo, hi = w.span in
  Fast.branch_on (is_place lo)
    ~then_:(fun () -> clear_right w)
    ~else_:(fun () ->
      let cut = next_place lo in
      Fast.branch_on
        Expr.Infix.(hi <= cut)
        ~then_:(fun () -> untag_tree w)
        ~else_:(fun () ->
          let** l = piece w ~lo ~hi:cut in
          let** l = untag_tree l in
          let** r = piece w ~lo:cut ~hi in
          let** r = clear_right r in
          join l r))

(** [sclear]: what is stored at [lo] of the window [w]. With [keep], a
    capability that it holds whole keeps its tag if its new place is one for a
    capability. *)
let clear ~keep ~lo (w : tree) =
  if CheriPlain.window_plain w then DR.ok w
  else if not keep then untag_tree w
  else
    Fast.branch_on
      Expr.Infix.(rest lo == rest (fst w.span))
      ~then_:(fun () -> clear_edges w)
      ~else_:(fun () -> untag_tree w)
