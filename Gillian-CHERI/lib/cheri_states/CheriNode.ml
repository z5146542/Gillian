(** The node layer at capabilities ([CheriNode.v]) *)

open Gil_syntax
open Monadic
include Cse_states.Node.Make (ListPayload)

let is_byte = function
  | Expr.Lit (String str) -> String.equal str (Chunk.to_string Mint8unsigned)
  | _ -> false

(** Whether the path allows [test]. The question may record a type for what it
    asks of, so it is put to a copy of the path. *)
let possible test =
  Delayed.of_resolver (fun ~curr_pc ->
      let answer = FOSolver.sat ~pc:(Pc.copy curr_pc) test in
      Delayed.resolve ~curr_pc (Delayed.return answer))

(** An array of bytes that a specification states holds integers and undefined
    bytes here. In the Rocq one of a known length may hold fragments of
    capabilities too ([byte_array_held]), and the library's node, which has no
    such array, would lose those cases without a word. So the array is refused
    by name if the path lets one of its elements be a fragment. Elements that
    are known to be integers or undefined pass, and so does an array of the
    class [{{ "int" }}], which says that all are integers.

    Each element has a question of its own: in one formula with another's test,
    an element that is an integer would make the whole of it false. *)
let produce (pred : Cse_states.Sigs.node_pred) ~lo ~ins ~outs =
  let open Delayed.Syntax in
  let go () = produce pred ~lo ~ins ~outs in
  match (pred, ins, outs) with
  | Array, [ Expr.Lit (Int count); ch ], [ xs ] when is_byte ch ->
      let count = max 0 (Z.to_int count) in
      let rec asks k =
        if k = count then go ()
        else
          let* fragment =
            possible (CapValue.is_fragment (Expr.list_nth xs k))
          in
          if fragment then
            failwith
              "CheriNode.produce: an array of bytes that may hold a fragment \
               of a capability is not covered; the class {{ \"int\" }} says \
               that its elements are integers"
          else asks (k + 1)
      in
      asks 0
  | _ -> go ()
