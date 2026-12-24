(* A node for testing the block tree: literal positions only, and values that
   are literal integers or opaque expressions. Undefined and zero runs keep no
   width and split into themselves; a stored value is kept as stored and splits
   into its little-endian bytes; anything else is a byte list. A symbolic
   position, or bytes of a symbolic value, declines. *)

open Gil_syntax
open Monadic
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module Chunk = Cse_memory.Chunk
module Sigs = Cse_memory.Cse_states.Sigs

type byte = U | Z | B of int [@@deriving yojson, eq]

type t =
  | Undef
  | Zeros
  | Single of string * Expr.t  (** chunk name, stored value *)
  | Bytes of byte list
[@@deriving yojson]

(* Whether merged zeros and undefined runs fold: the integer stack's
   [No_Fold] when false. *)
let folding = ref true

let pp_byte fmt = function
  | U -> Fmt.string fmt "u"
  | Z -> Fmt.string fmt "0"
  | B b -> Fmt.int fmt b

let pp fmt = function
  | Undef -> Fmt.string fmt "U"
  | Zeros -> Fmt.string fmt "Z"
  | Single (ch, v) -> Fmt.pf fmt "S(%s,%a)" ch Expr.pp v
  | Bytes bs -> Fmt.pf fmt "B[%a]" (Fmt.list ~sep:(Fmt.any ";") pp_byte) bs

let lit = function
  | Expr.Lit (Int z) -> Some (Z.to_int z)
  | _ -> None

let int_of_value = function
  | Expr.EList [ Expr.Lit (String ("int" | "long")); Expr.Lit (Int n) ] ->
      Some (Z.to_int n)
  | Expr.Lit (LList [ String ("int" | "long"); Int n ]) -> Some (Z.to_int n)
  | _ -> None

let typed_int chunk n =
  let ty = if Chunk.size chunk = 8 then "long" else "int" in
  Expr.EList [ Expr.string ty; Expr.int n ]

let bytes_of_int size n =
  List.init size (fun i ->
      let b = (n lsr (8 * i)) land 255 in
      if b = 0 then Z else B b)

let int_of_bytes bs =
  List.fold_right
    (fun b acc ->
      match (b, acc) with
      | _, None | U, _ -> None
      | Z, Some a -> Some (a * 256)
      | B b, Some a -> Some ((a * 256) + b))
    bs (Some 0)

let to_bytes n w =
  match n with
  | Undef -> Some (List.init w (fun _ -> U))
  | Zeros -> Some (List.init w (fun _ -> Z))
  | Bytes bs -> Some bs
  | Single (ch, v) -> (
      match int_of_value v with
      | Some i -> Some (bytes_of_int (Chunk.size (Chunk.of_string ch)) i)
      | None -> None)

let init ~size:_ = Undef

let folds = function
  | Undef | Zeros -> !folding
  | Single _ | Bytes _ -> false

let rec take n = function
  | x :: r when n > 0 -> x :: take (n - 1) r
  | _ -> []

let rec drop n = function
  | _ :: r when n > 0 -> drop (n - 1) r
  | l -> l

let split n ~lo ~hi ~at =
  match (n, lit lo, lit hi, lit at) with
  | Undef, _, _, _ -> DR.ok (Undef, Undef)
  | Zeros, _, _, _ -> DR.ok (Zeros, Zeros)
  | _, Some lo, Some hi, Some at -> (
      match to_bytes n (hi - lo) with
      | Some bs -> DR.ok (Bytes (take (at - lo) bs), Bytes (drop (at - lo) bs))
      | None -> DR.error "test node: bytes of a symbolic value")
  | _ -> DR.error "test node: symbolic split"

let merge ~left ~lo ~mid ~right ~hi =
  match (left, right) with
  | Undef, Undef -> Delayed.return Undef
  | Zeros, Zeros -> Delayed.return Zeros
  | _ -> (
      match (lit lo, lit mid, lit hi) with
      | Some lo, Some mid, Some hi -> (
          match (to_bytes left (mid - lo), to_bytes right (hi - mid)) with
          | Some a, Some b -> Delayed.return (Bytes (a @ b))
          | _ -> Delayed.return (Bytes []))
      | _ -> Delayed.return (Bytes []))

let store ~chunk v =
  match v with
  | Expr.Lit Undefined -> DR.ok Undef
  | v -> DR.ok (Single (Chunk.to_string chunk, v))

let load n ~lo ~hi ~chunk =
  match n with
  | Single (ch, v) when ch = Chunk.to_string chunk -> DR.ok v
  | Undef -> DR.ok (Expr.Lit Undefined)
  | Zeros -> DR.ok (typed_int chunk 0)
  | _ -> (
      match (lit lo, lit hi) with
      | Some lo, Some hi -> (
          match to_bytes n (hi - lo) with
          | Some bs when List.mem U bs -> DR.ok (Expr.Lit Undefined)
          | Some bs -> (
              match int_of_bytes bs with
              | Some i -> DR.ok (typed_int chunk i)
              | None -> DR.error "test node: load")
          | None -> DR.error "test node: load of a symbolic value")
      | _ -> DR.error "test node: symbolic load")

let chunk_of_string s = try Some (Chunk.of_string s) with Failure _ -> None
let aligned = Cse_memory.Cse_states.ByteArith.aligned

let chunk_of = function
  | Expr.Lit (String s) -> chunk_of_string s
  | _ -> None

let rm_hi (p : Sigs.node_pred) ~lo ~ins =
  let open Expr.Infix in
  match (p, ins) with
  | Single, [ ch ] ->
      Option.map (fun ch -> lo + Expr.int (Chunk.size ch)) (chunk_of ch)
  | Array, [ count; ch ] ->
      Option.map
        (fun ch -> lo + (count * Expr.int (Chunk.size ch)))
        (chunk_of ch)
  | (Hole | Zeros), [ hi ] -> Some hi
  | _ -> None

let produce (p : Sigs.node_pred) ~lo ~ins ~outs =
  match (rm_hi p ~lo ~ins, p, ins, outs) with
  | Some hi, Single, [ ch ], [ v ] ->
      let ch = Option.get (chunk_of ch) in
      Delayed.return (Single (Chunk.to_string ch, v), hi)
  | Some hi, Hole, _, [] -> Delayed.return (Undef, hi)
  | Some hi, Zeros, _, [] -> Delayed.return (Zeros, hi)
  | _ -> Delayed.vanish ()

let consume (p : Sigs.node_pred) n ~lo ~hi ~ins =
  match (p, n, ins) with
  | Single, Single (ch, v), [ Expr.Lit (String ch') ] when ch = ch' ->
      DR.ok [ v ]
  | Single, _, [ ch ] -> (
      match chunk_of ch with
      | Some chunk -> DR.map (load n ~lo ~hi ~chunk) (fun v -> [ v ])
      | None -> DR.error "test node: chunk")
  | Hole, Undef, _ -> DR.ok []
  | Zeros, Zeros, _ -> DR.ok []
  | _ -> DR.error "test node: consume"

let assertions n ~lo ~hi =
  match n with
  | Undef -> [ (lo, Sigs.Hole, [ hi ], []) ]
  | Zeros -> [ (lo, Sigs.Zeros, [ hi ], []) ]
  | Single (ch, v) -> [ (lo, Sigs.Single, [ Expr.string ch ], [ v ]) ]
  | Bytes _ -> []

let assertions_others _ ~lo:_ ~hi:_ = []

let lvars = function
  | Single (_, v) -> Expr.lvars v
  | _ -> SS.empty

let alocs = function
  | Single (_, v) -> Expr.alocs v
  | _ -> SS.empty

let substitution ~le_subst = function
  | Single (ch, v) -> Single (ch, le_subst v)
  | n -> n

let is_concrete = function
  | Single (_, v) -> Expr.is_concrete v
  | _ -> true
