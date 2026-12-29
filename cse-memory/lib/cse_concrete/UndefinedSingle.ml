(** The full single ([UndefinedSingle.v], [With_Undefined] over [With_Zero] over
    [Fragment_Single]), concretely: a value is the fragment single's ([Inner])
    or undefined ([Undefined]), and a cell likewise. Undefined is a value of the
    single, as zero is, so an array may hold undefined elements. The store is
    total: a value the fragment single declines is stored as undefined. A load
    that reads an undefined byte answers [VNull].

    The family of runs ([UniformFamily.v]) is the compact layer's: a run of
    zeros ([With_Zero]) and a run of undefined ([Undefined_Family]), as
    Gillian-C keeps its two runs ([SHeapTree.ml]). A fresh block holds the run
    of undefined.

    The port adds its float here ([GILLIAN_PORT.md] §8: the value at its chunk,
    undefined at any other): [Float f], a [single] at [float32] or a [float] at
    [float64], the chunk being its node's. A byte of one is a byte of that float
    ([Float_byte]), as a pointer's is its fragment, and all of them in order are
    the float again: what the port's symbolic node keeps as a slice ([Node.ml],
    [Sliced]). At an integer chunk each reads undefined, as Gillian-C reads a
    float at another chunk. A load at a float chunk is the compact layer's
    ([CompactNode.float_load]). *)

open NodeConfig

module Make (P : FragmentSingle.PAYLOAD) = struct
  module S = FragmentSingle.Make (P)

  type value =
    | Inner of S.value  (** [VInner]: the fragment single's value *)
    | Undefined  (** [VUndefined] *)
    | Float of float  (** the port's float, at its node's float chunk *)
    | Float_byte of float * chunk * int
        (** at the byte chunk, byte [i] of a float stored at a chunk *)

  (** One float: the same bits. [0.] and [-0.] differ in a byte. *)
  let equal_float f1 f2 =
    Int64.equal (Int64.bits_of_float f1) (Int64.bits_of_float f2)

  let equal_value a b =
    match (a, b) with
    | Inner x, Inner y -> S.equal_value x y
    | Undefined, Undefined -> true
    | Float f1, Float f2 -> equal_float f1 f2
    | Float_byte (f1, c1, i1), Float_byte (f2, c2, i2) ->
        equal_float f1 f2 && Chunk.equal c1 c2 && i1 = i2
    | _ -> false

  let pp_value fmt = function
    | Inner x -> S.pp_value fmt x
    | Undefined -> Fmt.string fmt "undef"
    | Float f -> Fmt.pf fmt "%g" f
    | Float_byte (f, _, i) -> Fmt.pf fmt "frag(%g)#%d" f i

  (** The value of a node at [ch] ([FragmentSingle.pp_at]). *)
  let pp_at ch fmt = function
    | Inner x -> S.pp_at ch fmt x
    | v -> pp_value fmt v

  (** The port's float store: a [single] at [float32], a [float] at [float64].
  *)
  let float_encode (v : Val.t) (ch : chunk) : value option =
    match (ch, v) with
    | Mfloat32, VSingle f | Mfloat64, VFloat f -> Some (Float f)
    | _ -> None

  (** [encode]: what the fragment single declines is undefined, at every
      well-formed chunk; the port's float chunks are well formed here, with the
      port's float first. *)
  let encode (v : Val.t) (ch : chunk) : value option =
    match S.encode v ch with
    | Some y -> Some (Inner y)
    | None -> (
        match float_encode v ch with
        | Some x -> Some x
        | None ->
            if chunk_wf ch || is_float_chunk ch then Some Undefined else None)

  (** [values_inner]: the fragment single's bytes of a byte list, or [None] at
      the first that is undefined or a float's. *)
  let rec values_inner : value list -> S.value list option = function
    | [] -> Some []
    | Inner y :: r -> Option.map (fun ys -> y :: ys) (values_inner r)
    | (Undefined | Float _ | Float_byte _) :: _ -> None

  (** [value_bytes] *)
  let value_bytes (x : value) (ch : chunk) : value list =
    match x with
    | Inner y -> List.map (fun b -> Inner b) (S.value_bytes y ch)
    | Undefined -> List.init (chunk_size ch) (fun _ -> Undefined)
    | Float f -> List.init (chunk_size ch) (fun i -> Float_byte (f, ch, i))
    | Float_byte _ -> [ x ]

  (** The float whose bytes these are, all of them and in order, with its chunk.
  *)
  let bytes_float (bs : value list) : (float * chunk) option =
    match bs with
    | Float_byte (f, ch, 0) :: _
      when List.equal equal_value bs (value_bytes (Float f) ch) -> Some (f, ch)
    | _ -> None

  (** [bytes_decode]: any byte that is undefined or a float's makes the read
      [VNull]. *)
  let bytes_decode (bs : value list) (ch : chunk) : Val.t option =
    match values_inner bs with
    | Some ys -> S.bytes_decode ys ch
    | None -> Some VNull

  (** [bytes_reconstitute]; the bytes of a float are that float. *)
  let bytes_reconstitute (bs : value list) : (value * chunk) option =
    match values_inner bs with
    | Some ys -> (
        match S.bytes_reconstitute ys with
        | Some (y, c) -> Some (Inner y, c)
        | None -> None)
    | None -> Option.map (fun (f, c) -> (Float f, c)) (bytes_float bs)

  (** [zero_value] *)
  let zero_value : value = Inner S.zero_value

  (** One byte of content, by whose it is: the fragment single's, undefined, or
      a float's. The Rocq reads a cell as a value at the byte chunk
      ([value_bytes]). *)
  type cell =
    | CInner of S.cell
    | CUndefined
    | CFloat of float * chunk * int  (** as [Float_byte] *)

  let equal_cell a b =
    match (a, b) with
    | CInner x, CInner y -> S.equal_cell x y
    | CUndefined, CUndefined -> true
    | CFloat (f1, c1, i1), CFloat (f2, c2, i2) ->
        equal_float f1 f2 && Chunk.equal c1 c2 && i1 = i2
    | _ -> false

  let pp_cell fmt = function
    | CInner c -> S.pp_cell fmt c
    | CUndefined -> Fmt.string fmt "U"
    | CFloat (f, _, i) -> Fmt.pf fmt "frag(%g)#%d" f i

  (** The cells of a value: its [value_bytes], as cells. *)
  let single_cells (x : value) (ch : chunk) : cell list =
    match x with
    | Inner y -> List.map (fun c -> CInner c) (S.single_cells y ch)
    | Undefined -> List.init (chunk_size ch) (fun _ -> CUndefined)
    | Float f -> List.init (chunk_size ch) (fun i -> CFloat (f, ch, i))
    | Float_byte (f, c, i) -> [ CFloat (f, c, i) ]

  (** {1 The family of runs} *)

  (** A member of the family ([Undefined_Family.uniform] over
      [With_Zero.uniform]): [UZeros] is [UInner UZeros], [UUndef] is [UUndef];
      the family below zeros has no member ([No_Uniform]). *)
  type uniform = UZeros | UUndef

  let equal_uniform (a : uniform) b = a = b

  (** [uniform_fresh]: what a fresh block holds. *)
  let uniform_fresh : uniform = UUndef

  (** [uniform_value] *)
  let uniform_value : uniform -> value = function
    | UZeros -> zero_value
    | UUndef -> Undefined

  (** The one cell a run of the member repeats: its [uniform_value], as a cell.
  *)
  let uniform_cell : uniform -> cell = function
    | UZeros -> CInner (S.CInner Z.zero)
    | UUndef -> CUndefined
end
