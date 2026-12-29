(** The single that stores a payload beside integers ([FragmentSingle.v],
    [Fragment_Single] over [Int_Single]), concretely: a value is the integer
    single's, or one byte of the payload. A whole payload stored at its chunk is
    its first byte; its bytes are its fragments; a complete, ordered run of one
    payload's fragments is that payload again. *)

open NodeConfig

(** [Payload] and [Pointer_Chunk_Config]: what is stored whole at a chunk of its
    own. *)
module type PAYLOAD = sig
  (** A whole one ([whole]) *)
  type whole

  (** One byte's content that is no integer's ([pbyte]) *)
  type byte

  val equal_byte : byte -> byte -> bool
  val pp_whole : whole Fmt.t
  val pp_byte : byte Fmt.t

  (** The chunk a whole one is stored at. It has as many fragments as the chunk
      has bytes. *)
  val chunk : chunk

  (** [Alignment_Config.chunk_aligned]: whether an access at the offset is
      aligned for the chunk *)
  val aligned : Z.t -> chunk -> bool

  (** [val_whole] *)
  val val_whole : Val.t -> whole option

  (** [whole_val] *)
  val whole_val : whole -> Val.t

  (** [cut]: fragment [i] of a whole one *)
  val cut : whole -> int -> byte

  (** [byte_whole]: the whole one a byte is a fragment of *)
  val byte_whole : byte -> whole option

  (** [shift]: the byte [k] places on in a run *)
  val shift : byte -> int -> byte

  (** [null_stores]: whether a null stored at [chunk] is the zero value *)
  val null_stores : bool

  (** [encode_byte]: what a store at the byte chunk builds beyond an inner
      store, where programs store one byte as a value *)
  val encode_byte : Val.t -> byte option

  (** What a load of one byte at the byte chunk reads ([outer_read]): its value,
      where programs load it, and [VNull] where they do not *)
  val byte_read : byte -> Val.t
end

(** A pointer, a block and an offset, at the pointer chunk ([PtrSingle.v]
    [Pointer_Payload]). No program stores or loads one byte of it. *)
module Pointer = struct
  type whole = string * Z.t

  (** [PtrByte b o i]: fragment [i] of the pointer [(b, o)] *)
  type byte = string * Z.t * int

  let equal_byte (b1, o1, i1) (b2, o2, i2) =
    String.equal b1 b2 && Z.equal o1 o2 && i1 = i2

  let pp_whole fmt (b, o) = Fmt.pf fmt "%s, %s" b (Z.to_string o)
  let pp_byte fmt (b, o, i) = Fmt.pf fmt "frag(%a)#%d" pp_whole (b, o) i
  let chunk = pointer_chunk
  let aligned = chunk_aligned

  let val_whole : Val.t -> whole option = function
    | VPtr (b, o) -> Some (b, o)
    | _ -> None

  let whole_val (b, o) : Val.t = VPtr (b, o)
  let cut (b, o) i : byte = (b, o, i)
  let byte_whole (b, o, _) = Some (b, o)
  let shift (b, o, i) k : byte = (b, o, (i + k) mod chunk_size chunk)
  let null_stores = true
  let encode_byte _ = None
  let byte_read _ : Val.t = VNull
end

module Make (P : PAYLOAD) = struct
  module IS = IntSingle

  (** [chunk_of_string]: of the capability chunks, the payload's own alone *)
  let chunk_of_string str : chunk option =
    match chunk_of_string str with
    | Some (Mcap _ as c) when not (Chunk.equal c P.chunk) -> None
    | c -> c

  type value =
    | Inner of IS.value
    | Piece of P.byte
        (** [Outer]: at the payload's chunk, the first byte of a whole one, for
            the whole of it; at the byte chunk, one byte *)

  let equal_value a b =
    match (a, b) with
    | Inner x, Inner y -> Z.equal x y
    | Piece x, Piece y -> P.equal_byte x y
    | _ -> false

  let pp_value fmt = function
    | Inner x -> IS.pp_value fmt x
    | Piece y -> P.pp_byte fmt y

  (** The value of a node at [ch]: a whole one at its chunk as itself. *)
  let pp_at ch fmt = function
    | Piece y as v -> (
        match P.byte_whole y with
        | Some x when Chunk.equal ch P.chunk ->
            Fmt.pf fmt "{{ %a }}" P.pp_whole x
        | _ -> pp_value fmt v)
    | v -> pp_value fmt v

  (** [encode_whole]: at the payload's chunk, a payload, or a null that stores
      there. *)
  let encode_whole (v : Val.t) : value option =
    match (P.val_whole v, v) with
    | Some x, _ -> Some (Piece (P.cut x 0))
    | None, VNull when P.null_stores -> Some (Inner IS.zero_value)
    | None, _ -> None

  (** [encode] *)
  let encode (v : Val.t) (ch : chunk) : value option =
    match
      if Chunk.equal ch P.chunk then encode_whole v
      else if Chunk.equal ch byte_chunk then
        Option.map (fun y -> Piece y) (P.encode_byte v)
      else None
    with
    | Some x -> Some x
    | None -> Option.map (fun x -> Inner x) (IS.encode v ch)

  (** [values_inner]: the inner bytes of a byte list, or [None] at the first
      piece. *)
  let rec values_inner : value list -> IS.value list option = function
    | [] -> Some []
    | Inner x :: r -> Option.map (fun xs -> x :: xs) (values_inner r)
    | Piece _ :: _ -> None

  (** [whole_bytes]: one payload's fragments, in order. *)
  let whole_bytes (x : P.whole) : value list =
    List.init (chunk_size P.chunk) (fun k -> Piece (P.cut x k))

  (** [bytes_whole]: [Some x] exactly when the bytes are [x]'s fragments, in
      order. *)
  let bytes_whole (bs : value list) : P.whole option =
    match bs with
    | Piece y :: _ -> (
        match P.byte_whole y with
        | Some x when List.equal equal_value bs (whole_bytes x) -> Some x
        | _ -> None)
    | _ -> None

  (** [outer_read]: what a window with a byte of the payload in it reads: the
      whole one whose fragments it is at the payload's chunk, the byte at the
      byte chunk, and [VNull] elsewhere. *)
  let outer_read (bs : value list) (ch : chunk) : Val.t =
    if Chunk.equal ch P.chunk then
      Option.fold ~none:Val.VNull ~some:P.whole_val (bytes_whole bs)
    else
      match bs with
      | [ Piece y ] when Chunk.equal ch byte_chunk -> P.byte_read y
      | _ -> VNull

  (** [bytes_decode]: inner bytes as the integer single reads them, and any
      other window by [outer_read]. *)
  let bytes_decode (bs : value list) (ch : chunk) : Val.t option =
    match values_inner bs with
    | Some xs -> IS.bytes_decode xs ch
    | None -> Some (outer_read bs ch)

  (** [bytes_reconstitute]: a complete, ordered run of one payload's fragments
      is that payload. *)
  let bytes_reconstitute (bs : value list) : (value * chunk) option =
    Option.map (fun x -> (Piece (P.cut x 0), P.chunk)) (bytes_whole bs)

  (** [value_bytes] *)
  let value_bytes (v : value) (ch : chunk) : value list =
    match v with
    | Inner x -> List.map (fun y -> Inner y) (IS.value_bytes x ch)
    | Piece y -> List.init (chunk_size ch) (fun k -> Piece (P.shift y k))

  (** [zero_value] *)
  let zero_value : value = Inner IS.zero_value

  (** One byte of content, by whose it is: the integer single's, or the
      payload's. The Rocq has no type for it, and reads a cell as a value at the
      byte chunk ([value_bytes]). *)
  type cell = CInner of Z.t | CFrag of P.byte

  let equal_cell a b =
    match (a, b) with
    | CInner x, CInner y -> Z.equal x y
    | CFrag x, CFrag y -> P.equal_byte x y
    | _ -> false

  let pp_cell fmt = function
    | CInner z -> Fmt.string fmt (Z.to_string z)
    | CFrag y -> P.pp_byte fmt y

  (** The cells of a value: its [value_bytes], as cells. *)
  let single_cells (v : value) (ch : chunk) : cell list =
    match v with
    | Inner x -> List.map (fun z -> CInner z) (IS.single_cells x ch)
    | Piece y -> List.init (chunk_size ch) (fun k -> CFrag (P.shift y k))
end
