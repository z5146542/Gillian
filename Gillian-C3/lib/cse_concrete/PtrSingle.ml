(** CompCert's integer-or-pointer single ([PtrSingle.v], [Ptr_Single] over
    [Int_Single]), concretely: a value is the integer single's, or a piece of a
    pointer, one fragment per byte. A pointer stored at the pointer chunk is its
    piece from fragment 0; its bytes are its fragments; a complete, ordered run
    of one pointer's fragments is that pointer again. *)

open NodeConfig
module IS = IntSingle

type value =
  | Inner of IS.value
  | Piece of string * Z.t * int
      (** [Piece (b, o, nth)]: the pointer [(b, o)] from fragment [nth] *)

let equal_value a b =
  match (a, b) with
  | Inner x, Inner y -> Z.equal x y
  | Piece (b1, o1, n1), Piece (b2, o2, n2) ->
      String.equal b1 b2 && Z.equal o1 o2 && n1 = n2
  | _ -> false

let pp_value fmt = function
  | Inner x -> IS.pp_value fmt x
  | Piece (b, o, n) -> Fmt.pf fmt "frag(%s, %s)#%d" b (Z.to_string o) n

(** [encode_ptr]: what a store at the pointer chunk builds beyond an inner
    store: a pointer is its piece from 0, a null the zero value. *)
let encode_ptr (v : Val.t) : value option =
  match v with
  | VPtr (b, o) -> Some (Piece (b, o, 0))
  | VNull -> Some (Inner IS.zero_value)
  | _ -> None

(** [encode] *)
let encode (v : Val.t) (ch : chunk) : value option =
  match if Chunk.equal ch pointer_chunk then encode_ptr v else None with
  | Some x -> Some x
  | None -> Option.map (fun x -> Inner x) (IS.encode v ch)

(** [values_inner]: the inner bytes of a byte list, or [None] at the first
    piece. *)
let rec values_inner : value list -> IS.value list option = function
  | [] -> Some []
  | Inner x :: r -> Option.map (fun xs -> x :: xs) (values_inner r)
  | Piece _ :: _ -> None

(** [frag_pieces]: one pointer's fragments [0 .. pointer_size - 1]. *)
let frag_pieces (b : string) (o : Z.t) : value list =
  List.init pointer_size (fun k -> Piece (b, o, k))

(** [piece_run]: [Some (b, o)] exactly when the bytes are that pointer's
    fragments, in order. *)
let piece_run (bs : value list) : (string * Z.t) option =
  match bs with
  | Piece (b, o, _) :: _ ->
      if List.equal equal_value bs (frag_pieces b o) then Some (b, o) else None
  | _ -> None

(** [bytes_decode]: inner bytes as the integer single reads them; one whole
    pointer's fragments as the pointer at the pointer chunk and [VNull] at any
    other; anything else [VNull]. *)
let bytes_decode (bs : value list) (ch : chunk) : Val.t option =
  match values_inner bs with
  | Some xs -> IS.bytes_decode xs ch
  | None -> (
      match piece_run bs with
      | Some (b, o) ->
          Some (if Chunk.equal ch pointer_chunk then Val.VPtr (b, o) else VNull)
      | None -> Some VNull)

(** [bytes_reconstitute]: a complete, ordered run of one pointer's fragments is
    that pointer. *)
let bytes_reconstitute (bs : value list) : (value * chunk) option =
  match piece_run bs with
  | Some (b, o) -> Some (Piece (b, o, 0), pointer_chunk)
  | None -> None

(** [value_bytes] *)
let value_bytes (v : value) (ch : chunk) : value list =
  match v with
  | Inner x -> List.map (fun y -> Inner y) (IS.value_bytes x ch)
  | Piece (b, o, i) ->
      List.init (chunk_size ch) (fun k ->
          Piece (b, o, (i + k) mod pointer_size))

(** [zero_value] *)
let zero_value : value = Inner IS.zero_value

(** A cell ([cell_ind]): the integer single's byte, or one fragment of a
    pointer. *)
type cell = CInner of Z.t | CFrag of string * Z.t * int

let equal_cell a b =
  match (a, b) with
  | CInner x, CInner y -> Z.equal x y
  | CFrag (b1, o1, i1), CFrag (b2, o2, i2) ->
      String.equal b1 b2 && Z.equal o1 o2 && i1 = i2
  | _ -> false

let pp_cell fmt = function
  | CInner z -> Fmt.string fmt (Z.to_string z)
  | CFrag (b, o, i) -> Fmt.pf fmt "frag(%s, %s)#%d" b (Z.to_string o) i

(** [single_cells] *)
let single_cells (v : value) (ch : chunk) : cell list =
  match v with
  | Inner x -> List.map (fun z -> CInner z) (IS.single_cells x ch)
  | Piece (b, o, i) ->
      List.init (chunk_size ch) (fun k ->
          CFrag (b, o, (i + k) mod pointer_size))
