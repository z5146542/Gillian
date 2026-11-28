(** Chunks, integer wraps and bytes for the CSE node layer, at the CompCert
    configuration ([bot_theories/IntSingle.v], [PtrSingle.v],
    [CC_NodeInstantiation.v]).

    Every integer division and modulus here rounds down, as Rocq's [Z.div] and
    [Z.modulo] do in [IntSingle.chunk_norm] and [IntSingle.sbyte_of]. Literals
    are folded here, with [Z.fdiv] and [Z.erem]. A symbolic modulus by [m] is
    written [((e mod m) + m) mod m], and a symbolic division is only ever
    applied to a dividend that is non-negative: Gillian's SMT encoding of
    [IMod]/[IDiv] rounds down, but its concrete evaluator, which the reducer
    applies to literals ([CExprEval.ml], [Reduction.ml]), truncates toward zero,
    and the two forms used here mean the same under both. *)

open Gil_syntax

(** The byte order of a multi-byte integer: [false] is little-endian, CompCert's
    x86-64 target, which is the configuration the CSE simulations are proved for
    ([CC_Big_Endian_Config.is_big_endian := Archi.big_endian]). *)
let big_endian = ref false

(* ------------------------------------------------------------------ *)
(* Chunks                                                              *)
(* ------------------------------------------------------------------ *)

(** CSE names six integer chunks ([CC_Chunk_Naming_Config]). The pointer chunk
    is [(true, 3)], CompCert's [Mptr] under [Archi.ptr64], which CSE names
    ["int64"] ([CC_Pointer_Chunk_Config]): [Mptr] is read as [Mint64]
    everywhere. The two float chunks are not CSE's; the port's float single
    lives at them. *)
let norm_chunk : Chunk.t -> Chunk.t = function
  | Mptr -> Mint64
  | c -> c

let is_float_chunk c =
  match norm_chunk c with
  | Mfloat32 | Mfloat64 -> true
  | _ -> false

let size c = Chunk.size (norm_chunk c)
let bits c = 8 * size c

(** [Mint32] and [Mint64] are signed, as [val_cc_to_cse] reads them
    ([CC_Chunk_Naming_Config]). *)
let is_signed c =
  match norm_chunk c with
  | Mint8signed | Mint16signed | Mint32 | Mint64 -> true
  | _ -> false

let pointer_chunk = Chunk.Mint64
let byte_chunk = Chunk.Mint8unsigned
let pointer_width = 8
let is_pointer_chunk c = Chunk.equal (norm_chunk c) pointer_chunk

(** The chunks where a pointer value is an array element: whole pointers at the
    pointer chunk, one fragment each at the byte chunk
    ([Ptr_Single.ptr_chunk_b]). *)
let holds_pointers c =
  match norm_chunk c with
  | Mint64 | Mint8unsigned -> true
  | _ -> false

(** A chunk named in a resource. ["ptr"] is Gillian-C's name for [Mptr]. *)
let chunk_of_name = function
  | "int8signed" -> Some Chunk.Mint8signed
  | "int8unsigned" -> Some Chunk.Mint8unsigned
  | "int16signed" -> Some Chunk.Mint16signed
  | "int16unsigned" -> Some Chunk.Mint16unsigned
  | "int32" -> Some Chunk.Mint32
  | "int64" | "ptr" -> Some Chunk.Mint64
  | "float32" -> Some Chunk.Mfloat32
  | "float64" -> Some Chunk.Mfloat64
  | _ -> None

let chunk_of_expr : Expr.t -> Chunk.t option = function
  | Lit (String s) -> chunk_of_name s
  | _ -> None

let name_of_chunk c = Chunk.to_string (norm_chunk c)
let chunk_expr c = Expr.string (name_of_chunk c)

(* ------------------------------------------------------------------ *)
(* Literals and rounding-down arithmetic                               *)
(* ------------------------------------------------------------------ *)

let lit_int : Expr.t -> Z.t option = function
  | Lit (Int z) -> Some z
  | _ -> None

let lit_int_opt e = Option.map Z.to_int (lit_int e)
let zpow2 n = Z.shift_left Z.one n
let z256 = Z.of_int 256

(** [e mod m], rounding down, for a positive literal [m]. *)
let fmod (e : Expr.t) (m : Z.t) : Expr.t =
  match e with
  | Lit (Int z) -> Expr.int_z (Z.erem z m)
  | _ when Z.equal m Z.one -> Expr.zero_i
  | _ ->
      let m_e = Expr.int_z m in
      BinOp (BinOp (BinOp (e, IMod, m_e), IPlus, m_e), IMod, m_e)

(** [e mod m] for an [e] known to be non-negative, such as an offset. *)
let fmod_nonneg (e : Expr.t) (m : Z.t) : Expr.t =
  match e with
  | Lit (Int z) -> Expr.int_z (Z.erem z m)
  | _ when Z.equal m Z.one -> Expr.zero_i
  | _ -> BinOp (e, IMod, Expr.int_z m)

(** [e / d] for an [e] known to be non-negative. *)
let fdiv_nonneg (e : Expr.t) (d : Z.t) : Expr.t =
  match e with
  | Lit (Int z) -> Expr.int_z (Z.fdiv z d)
  | _ when Z.equal d Z.one -> e
  | BinOp (x, ITimes, Lit (Int k)) when Z.equal k d -> x
  | BinOp (Lit (Int k), ITimes, x) when Z.equal k d -> x
  | _ -> BinOp (e, IDiv, Expr.int_z d)

(* ------------------------------------------------------------------ *)
(* The two's-complement wrap                                           *)
(* ------------------------------------------------------------------ *)

(** The integer a chunk holds for [e]: [e] modulo [2^b], read signed at a signed
    chunk ([NodeConfig.encode_wrap], [IntSingle.chunk_norm]). *)
let wrap (ch : Chunk.t) (e : Expr.t) : Expr.t =
  let b = bits ch in
  let m = zpow2 b in
  if is_signed ch then
    let h = zpow2 (b - 1) in
    match e with
    | Lit (Int z) -> Expr.int_z (Z.sub (Z.erem (Z.add z h) m) h)
    | _ -> Expr.Infix.(fmod (e + Expr.int_z h) m - Expr.int_z h)
  else fmod e m

(** Whether [e] lies in the chunk's range, where the wrap is the identity
    ([IntSingle.sin_range]). *)
let in_range (ch : Chunk.t) (e : Expr.t) : Expr.t =
  let b = bits ch in
  let lo, hi =
    if is_signed ch then (Z.neg (zpow2 (b - 1)), zpow2 (b - 1))
    else (Z.zero, zpow2 b)
  in
  Expr.Infix.(Expr.int_z lo <= e && e < Expr.int_z hi)

(* ------------------------------------------------------------------ *)
(* Bytes                                                               *)
(* ------------------------------------------------------------------ *)

(** Byte [k] of the integer [e], least significant first: [(e / 256^k) mod 256]
    ([IntSingle.sbyte_of]), written as [(e mod 256^(k+1)) / 256^k] so that the
    division has a non-negative dividend. *)
let byte_of (e : Expr.t) (k : int) : Expr.t =
  match e with
  | Lit (Int z) -> Expr.int_z (Z.erem (Z.fdiv z (zpow2 (8 * k))) z256)
  | _ ->
      if k = 0 then fmod e z256
      else BinOp (fmod e (zpow2 (8 * (k + 1))), IDiv, Expr.int_z (zpow2 (8 * k)))

(** The significance of the byte at address [p] of an [n]-byte value
    ([IntSingle.le_index]). *)
let le_index n p = if !big_endian then n - 1 - p else p

(** The bytes of the integer [e] at chunk [ch], in address order
    ([IntSingle.z_to_bytes] through [ssingle_cell]). *)
let bytes_of_int (e : Expr.t) (ch : Chunk.t) : Expr.t list =
  let n = size ch in
  List.init n (fun p -> byte_of e (le_index n p))

(** Whether [e] is visibly a byte: a literal in [\[0, 256)], or one of the forms
    [byte_of] builds ([IntSingle.sbyte_in_range]). *)
let is_visible_byte (e : Expr.t) : bool =
  match e with
  | Lit (Int z) -> Z.leq Z.zero z && Z.lt z z256
  | BinOp (_, IMod, Lit (Int m)) -> Z.equal m z256
  | BinOp (BinOp (_, IMod, Lit (Int m)), IDiv, Lit (Int d)) ->
      Z.equal m (Z.mul d z256)
  | _ -> false

(** A byte as it enters a reassembly: as it is where it is visibly a byte, and
    taken modulo 256 otherwise ([IntSingle.sbyte_norm]). *)
let byte_norm (e : Expr.t) : Expr.t =
  if is_visible_byte e then e else fmod e z256

(** The non-negative integer the bytes [bs] (address order) spell:
    [b0 + 256 * (b1 + 256 * (...))] in little-endian order, the last byte
    unmultiplied ([IntSingle.sbytes_to_z]). Literals fold. *)
let unsigned_of_bytes (bs : Expr.t list) : Expr.t =
  let bs = List.map byte_norm bs in
  let le = if !big_endian then List.rev bs else bs in
  match
    List.map lit_int le
    |> List.fold_left
         (fun acc o ->
           match (acc, o) with
           | Some l, Some z -> Some (z :: l)
           | _ -> None)
         (Some [])
  with
  | Some rev_zs ->
      Expr.int_z
        (List.fold_left (fun acc z -> Z.add (Z.mul acc z256) z) Z.zero rev_zs)
  | None ->
      let rec go = function
        | [] -> Expr.zero_i
        | [ b ] -> b
        | b :: rest -> Expr.Infix.(b + (go rest * Expr.int_z z256))
      in
      go le

(** What a load at [ch] reads off its [size ch] bytes [bs]: their integer,
    wrapped at the chunk ([IntSingle.sbytes_load]). The integer is non-negative
    and below [2^b], so at an unsigned chunk it is the answer, and at a signed
    one the wrap divides a non-negative number. *)
let int_of_bytes (bs : Expr.t list) (ch : Chunk.t) : Expr.t =
  let u = unsigned_of_bytes bs in
  if not (is_signed ch) then u
  else
    let b = bits ch in
    let m = zpow2 b and h = zpow2 (b - 1) in
    match u with
    | Lit (Int z) -> Expr.int_z (Z.sub (Z.erem (Z.add z h) m) h)
    | _ -> Expr.Infix.(fmod_nonneg (u + Expr.int_z h) m - Expr.int_z h)

(* ------------------------------------------------------------------ *)
(* Pointers and their fragments                                        *)
(* ------------------------------------------------------------------ *)

(** The location and offset of a pointer value [{{ loc, ofs }}]. *)
let ptr_parts (p : Expr.t) : Expr.t * Expr.t =
  match p with
  | EList [ l; o ] -> (l, o)
  | Lit (LList [ l; o ]) -> (Lit l, Lit o)
  | _ -> (Expr.list_nth p 0, Expr.list_nth p 1)

let z8 = Z.of_int pointer_width

(** Fragment [i] of the pointer [p], as the pointer value whose offset packs the
    index: [{{ loc, ofs * 8 + i }}] ([Ptr_Single.frag_val], symbolically
    [sfrag_val]). *)
let frag_value (p : Expr.t) (i : Expr.t) : Expr.t =
  let l, o = ptr_parts p in
  EList [ l; Expr.Infix.((o * Expr.int_z z8) + i) ]

(** The pointer and the index a fragment value encodes ([Ptr_Single.sfrag_ptr],
    [sfrag_idx]): division and remainder of its offset by 8, read off the form
    [frag_value] builds where possible. *)
let frag_of_value (f : Expr.t) : Expr.t * Expr.t =
  let l, o = ptr_parts f in
  let is8 z = Z.equal z z8 in
  match o with
  | Lit (Int z) ->
      (EList [ l; Expr.int_z (Z.fdiv z z8) ], Expr.int_z (Z.erem z z8))
  | BinOp (x, ITimes, Lit (Int k)) when is8 k -> (EList [ l; x ], Expr.zero_i)
  | BinOp (BinOp (x, ITimes, Lit (Int k)), IPlus, Lit (Int i))
    when is8 k && Z.leq Z.zero i && Z.lt i z8 -> (EList [ l; x ], Expr.int_z i)
  | _ ->
      let r = fmod o z8 in
      (EList [ l; BinOp (Expr.Infix.(o - r), IDiv, Expr.int_z z8) ], r)
