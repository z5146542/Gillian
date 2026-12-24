(** The questions of the two refusing moves ([CheriRefusals.v]): whether the
    window holds a capability that the move would store with its tag. Each is a
    question to the value of a whole place of the window. *)

open Cse_concrete.Val
open CheriMemory
open ShapedTree
open CheriMoveEntry

(** [asks_tag]: a capability with its tag on *)
let asks_tag = function
  | VCap c -> c.tag
  | _ -> false

(** [asks_local]: one with its tag on that is not global *)
let asks_local = function
  | VCap c -> CapValue.tagged_local c
  | _ -> false

(** [place_value]: what a load of a capability at [k] of the window answers. So
    one is found however the leaves cut it, and a place with a byte overwritten
    holds none. *)
let place_value w k =
  match root_load (Some w) k (Z.add k width) with
  | Some (n, _) -> TN.tload n CheriConfig.cap_chunk
  | None -> None

(** [window_says]: [lo] is as far past a place as the window's own start is, and
    [ask] is true of one of the places that the window covers. Plain memory
    loads as no capability, so a plain window is not read. *)
let window_says ask lo w =
  let hi = range_hi w in
  let rec from k =
    Z.leq (Z.add k width) hi
    && (Option.fold ~none:false ~some:ask (place_value w k)
       || from (Z.add k width))
  in
  Z.equal (rest lo) (rest (range_lo w))
  && (not (CheriPlain.window_plain w))
  && from (place_up (range_lo w))
