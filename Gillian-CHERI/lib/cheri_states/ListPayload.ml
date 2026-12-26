(** What the capability's node stores beside integers ([CapSingle.v]
    [Capability_Payload], over [FragmentSingle.v]): a capability, as its list,
    at the capability's chunk, and one byte of it, a fragment, at the unsigned
    byte chunk. A raw element here is the value itself. *)

open Gil_syntax
open Cse_states.FragmentSingle
module Delayed = Monadic.Delayed
module SVal = MonadicSVal

let chunk = CheriConfig.cap_chunk
let is_byte ch = Chunk.equal ch Cse_states.ByteArith.byte_chunk

(** [Capability_Alignment_Config]: a multiple of the width at the capability's
    chunk, and no rule at the others *)
let aligned ofs ch =
  if Chunk.equal ch chunk then Cse_states.ByteArith.aligned ofs ch
  else Expr.true_

let byte_stores = true
let slices = true

(** A fragment, as its value *)
type frag = Expr.t

(** What an element at the chunk is if it is no integer and not undefined
    ([elem_ty]). At the byte chunk the Rocq's element is any list, and
    [CheriPlaced.v] has it a fragment. *)
let own_kind ch v =
  if Chunk.equal ch chunk then CapValue.is_cap v
  else if is_byte ch then CapValue.is_fragment v
  else Expr.false_

(** [encode], by the kinds of value. NULL is the integer that it is. *)
let of_gil_expr ch v : frag stored option Delayed.t =
  let open Delayed.Syntax in
  let* v = Delayed.reduce v in
  let stores s () = Delayed.return (Some s) in
  CheriActions.(
    by_kind
      [
        (is_undef v, stores (Value SUndefined));
        (is_int v, stores (Value (SVint (number v))));
        ( own_kind ch v,
          stores (if is_byte ch then Fragment v else Value (Scap v)) );
      ]
      ~none:(fun () -> Delayed.return None))

let raw_of_sval : SVal.t -> Expr.t = function
  | Scap c -> c
  | _ -> invalid_arg "ListPayload: not a capability's value"

let sval_of_raw c : SVal.t = Scap c

let is_visible (e : Expr.t) =
  let by_form test = Expr.equal (test e) Expr.true_ in
  match e with
  | EList _ | Lit (LList _) ->
      by_form CapValue.is_cap || by_form CapValue.is_fragment
  | _ -> false

let learned ch (e : Expr.t) =
  let types =
    match e with
    | LVar x -> [ (x, Type.ListType) ]
    | _ -> []
  in
  ([ own_kind ch e ], types)

let cut c i = CapValue.fragment (Expr.int i) c
let frag_value f = f
let frag_of_value v = v

(** No specification writes a capability's fragments out ([CheriNode.produce]).
*)
let written_fragment _ = None

(** [srun] *)
let join fs =
  let c = CapValue.fragment_cap (List.hd fs) in
  let conditions j f =
    Expr.Infix.[ CapValue.fragment_cap f == c; CapValue.index f == Expr.int j ]
  in
  ( c,
    List.concat (List.mapi conditions fs)
    |> List.filter (fun e -> not (Expr.equal e Expr.true_)) )
