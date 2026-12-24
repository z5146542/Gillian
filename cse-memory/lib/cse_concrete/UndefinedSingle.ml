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
    [float64], the chunk being its node's. Its bytes are undefined, as Gillian-C
    reads a float at another chunk, and as the port's symbolic node holds it
    ([Node.ml], [KFloat]). A load at a float chunk is the compact layer's
    ([CompactNode.float_load]). *)

open NodeConfig

module Make (P : FragmentSingle.PAYLOAD) = struct
  module S = FragmentSingle.Make (P)

  type value =
    | Inner of S.value  (** [VInner]: the fragment single's value *)
    | Undefined  (** [VUndefined] *)
    | Float of float  (** the port's float, at its node's float chunk *)

  let equal_value a b =
    match (a, b) with
    | Inner x, Inner y -> S.equal_value x y
    | Undefined, Undefined -> true
    | Float f1, Float f2 -> Float.equal f1 f2
    | _ -> false

  let pp_value fmt = function
    | Inner x -> S.pp_value fmt x
    | Undefined -> Fmt.string fmt "undef"
    | Float f -> Fmt.pf fmt "%g" f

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
      the first undefined one. *)
  let rec values_inner : value list -> S.value list option = function
    | [] -> Some []
    | Inner y :: r -> Option.map (fun ys -> y :: ys) (values_inner r)
    | (Undefined | Float _) :: _ -> None

  (** [value_bytes]; a float's bytes are undefined. *)
  let value_bytes (x : value) (ch : chunk) : value list =
    match x with
    | Inner y -> List.map (fun b -> Inner b) (S.value_bytes y ch)
    | Undefined | Float _ -> List.init (chunk_size ch) (fun _ -> Undefined)

  (** [bytes_decode]: any undefined byte makes the read [VNull]. *)
  let bytes_decode (bs : value list) (ch : chunk) : Val.t option =
    match values_inner bs with
    | Some ys -> S.bytes_decode ys ch
    | None -> Some VNull

  (** [bytes_reconstitute] *)
  let bytes_reconstitute (bs : value list) : (value * chunk) option =
    match values_inner bs with
    | Some ys -> (
        match S.bytes_reconstitute ys with
        | Some (y, c) -> Some (Inner y, c)
        | None -> None)
    | None -> None

  (** [zero_value] *)
  let zero_value : value = Inner S.zero_value

  (** A cell ([cell_ind]): the fragment single's, or undefined. *)
  type cell = CInner of S.cell | CUndefined

  let equal_cell a b =
    match (a, b) with
    | CInner x, CInner y -> S.equal_cell x y
    | CUndefined, CUndefined -> true
    | _ -> false

  let pp_cell fmt = function
    | CInner c -> S.pp_cell fmt c
    | CUndefined -> Fmt.string fmt "U"

  (** [single_cells]; a float's cells are undefined. *)
  let single_cells (x : value) (ch : chunk) : cell list =
    match x with
    | Inner y -> List.map (fun c -> CInner c) (S.single_cells y ch)
    | Undefined | Float _ -> List.init (chunk_size ch) (fun _ -> CUndefined)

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

  (** [uniform_cell] *)
  let uniform_cell : uniform -> cell = function
    | UZeros -> CInner (S.CInner Z.zero)
    | UUndef -> CUndefined
end
