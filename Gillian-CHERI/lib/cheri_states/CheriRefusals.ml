(** The questions of the two refusing moves ([CheriRefusals.v],
    [Symbolic_Window_Question]): whether the window holds a capability that the
    move would store with its tag. Each is a question to the value of a whole
    place of the window. *)

open Gil_syntax
open Monadic
open CheriMoveEntry
open DR.Syntax

(** [sasks_tag]: a capability with its tag on *)
let asks_tag = CapValue.tag

(** [sasks_local]: one with its tag on that is not global *)
let asks_local = CapValue.tagged_local

(** [splace_says]: a load of a capability at [k] of the window answers one, and
    [ask] is true of it. So one is found however the leaves cut it, and a place
    with a byte overwritten holds none. *)
let place_says ask w k : (Expr.t, string) DR.t =
  let** place = piece w ~lo:k ~hi:Expr.Infix.(k + Expr.int width) in
  match place.node with
  | NotOwned _ -> DR.error "a window that is not all owned"
  | Owned n -> (
      let++ r =
        CheriNode.load_read n ~w:(Expr.int width) CheriConfig.cap_chunk
      in
      match r with
      | RPtr c -> ask c
      | RInt _ | RFloat _ | RUndef -> Expr.false_)

(** [sfirst_place]: the first place of a window of [n] bytes from [lo] on, and
    how many there are. A start that is no literal is a place, or has one after
    it, and then the bytes that are left over by the width are enough for one
    more or are not. *)
let first_place lo n : (Expr.t * int) Delayed.t =
  let places = n / width and over = n mod width in
  match A.lit_int lo with
  | Some k ->
      let before = Z.to_int (Z.erem (Z.neg k) (Z.of_int width)) in
      Delayed.return
        (Expr.int_z (Z.add k (Z.of_int before)), max 0 (n - before) / width)
  | None ->
      let from start count () = Delayed.return (start, count) in
      let next = next_place lo in
      Fast.branch_on (is_place lo) ~then_:(from lo places) ~else_:(fun () ->
          if over = 0 then from next (places - 1) ()
          else
            Fast.branch_on
              Expr.Infix.(Expr.int Stdlib.(width - over) <= rest lo)
              ~then_:(from next places)
              ~else_:(from next (places - 1)))

(** [splaces_say]: the answers of the places, joined *)
let rec places_say ask w k count =
  if count = 0 then DR.ok Expr.false_
  else
    let** here = place_says ask w k in
    let++ later =
      places_say ask w Expr.Infix.(k + Expr.int width) (count - 1)
    in
    Expr.Infix.(here || later)

(** [swindow_says]: [lo] is as far past a place as the window's own start is,
    and [ask] is true of one of the places that the window covers. *)
let window_says ask ~lo (w : CheriTree.tree) : (bool, string) DR.t =
  let open Delayed.Syntax in
  let start, stop = w.span in
  let answer b () = DR.ok b in
  let* bytes = Delayed.reduce Expr.Infix.(stop - start) in
  let bytes = A.lit_int_opt bytes in
  let small = Option.fold ~none:false ~some:(fun n -> n < width) bytes in
  if CheriPlain.window_plain w || small then answer false ()
  else
    Fast.branch_on
      Expr.Infix.(rest lo == rest start)
      ~else_:(answer false)
      ~then_:(fun () ->
        match bytes with
        | None ->
            DR.error
              "a move that may refuse a capability of an array of unknown \
               length"
        | Some n ->
            let* k, count = first_place start n in
            let** says = places_say ask w k count in
            Fast.branch_on says ~then_:(answer true) ~else_:(answer false))
