(** The four moves ([CheriMove.v]): what each stores of the window that it read,
    by what it does with the tags in it. The two that refuse look at the window
    before the block does. *)

open Monadic
module DR = Delayed_result

(** Why a move stores nothing *)
type stop =
  | Refused of string
      (** an error: the permission that the capability of the destination lacks
      *)
  | Not_covered of string
      (** an abort: the model has no answer for the window *)
[@@deriving show, yojson]

let not_covered r = DR.map_error r (fun why -> Not_covered why)

(** [Refuse_Tags]: [name] is the error if [ask] is true of a capability that
    would keep its tag. *)
let unless ask name ~lo w k =
  let open DR.Syntax in
  let** refused = not_covered (CheriRefusals.window_says ask ~lo w) in
  if refused then DR.error (Refused name) else k ()

(** The move entries [Keep], [Clear], [Refuse] and [Refuse_Local] of
    [CheriMemory16.v] *)
let stored (tags : Actions.move_tags) ~lo w : (CheriTree.tree, stop) DR.t =
  let clear keep () = not_covered (CheriMoveEntry.clear ~keep ~lo w) in
  match tags with
  | Keep -> clear true ()
  | Clear -> clear false ()
  | Refuse ->
      unless CheriRefusals.asks_tag "PermitStoreCapViolation" ~lo w
        (clear false)
  | Refuse_local ->
      unless CheriRefusals.asks_local "PermitStoreLocalCapViolation" ~lo w
        (clear true)
