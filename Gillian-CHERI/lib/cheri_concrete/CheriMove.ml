(** The four moves ([CheriMove.v], [CheriShapedMemory.v]): the memory's one
    move, by what it does with the tags in its window. The two that refuse look
    at the window that is to be stored, before the block does. *)

open Cse_concrete.Val
open CheriMemory

(** [Refuse_Tags]: the error's name if [ask] is true of a capability that would
    keep its tag *)
let refused ask name lo w =
  if CheriRefusals.window_says ask lo w then Some [ VString name ] else None

(** The move entries [Keep], [Clear], [Refuse] and [Refuse_Local] of
    [CheriMemory16.v] *)
let move_step (tags : Actions.move_tags) mu vs =
  let run ?paste_refused keep =
    let pasted = CheriMoveEntry.pasted ~keep in
    ShapedMemory.Move.move_step ~pasted ?paste_refused mu vs
  in
  match tags with
  | Keep -> run true
  | Clear -> run false
  | Refuse ->
      let asks = CheriRefusals.asks_tag in
      run false ~paste_refused:(refused asks "PermitStoreCapViolation")
  | Refuse_local ->
      let asks = CheriRefusals.asks_local in
      run true ~paste_refused:(refused asks "PermitStoreLocalCapViolation")
