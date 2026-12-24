(** The integer single ([IntSingle.v], [Int_Single]), concretely: a value is an
    integer, held as the chunk's wrap of what was stored, and its bytes are
    unsigned bytes in the configured order. *)

open NodeConfig

type value = Z.t

let byte_mask = Z.of_int 255

(** [z_to_bytes_le]: the [n] bytes of [v], least significant first. *)
let rec z_to_bytes_le (v : Z.t) (n : int) : Z.t list =
  if n <= 0 then []
  else Z.logand v byte_mask :: z_to_bytes_le (Z.shift_right v 8) (n - 1)

(** [z_to_bytes] *)
let z_to_bytes (v : Z.t) (n : int) : Z.t list =
  let le = z_to_bytes_le v n in
  if is_big_endian () then List.rev le else le

(** [bytes_to_z_le] *)
let rec bytes_to_z_le : Z.t list -> Z.t = function
  | [] -> Z.zero
  | b :: rest ->
      Z.logor (Z.logand b byte_mask) (Z.shift_left (bytes_to_z_le rest) 8)

(** [bytes_to_z] *)
let bytes_to_z (bytes : Z.t list) : Z.t =
  bytes_to_z_le (if is_big_endian () then List.rev bytes else bytes)

(** [chunk_norm]: the signed or unsigned representative at the chunk's width.
    [Z.erem] is Rocq's [mod] at a positive divisor. *)
let chunk_norm (ch : chunk) (z : Z.t) : Z.t =
  let b = 8 * chunk_size ch in
  let m = Z.shift_left Z.one b in
  if signed ch then
    let h = Z.shift_left Z.one (b - 1) in
    Z.sub (Z.erem (Z.add z h) m) h
  else Z.erem z m

(** [encode_int] *)
let encode_int (i : Z.t) (ch : chunk) : value option =
  if chunk_wf ch then Some (chunk_norm ch i) else None

(** [encode]: an integer or a natural number stores its wrap; nothing else has
    an integer single. *)
let encode (v : Val.t) (ch : chunk) : value option =
  match v with
  | VInt i -> encode_int i ch
  | VNat n -> encode_int n ch
  | _ -> None

(** [bytes_load], [bytes_decode] *)
let bytes_decode (bs : value list) (ch : chunk) : Val.t option =
  if chunk_wf ch then Some (Val.VInt (chunk_norm ch (bytes_to_z bs))) else None

(** [value_bytes] *)
let value_bytes (v : value) (ch : chunk) : value list =
  z_to_bytes v (chunk_size ch)

(** [bytes_reconstitute]: a run of bytes is never one integer again. *)
let bytes_reconstitute (_ : value list) : (value * chunk) option = None

(** [zero_value] *)
let zero_value : value = Z.zero

(** [single_cells]: the cells are the bytes; [CByte z] is [z]. *)
let single_cells (v : value) (ch : chunk) : Z.t list = value_bytes v ch

let pp_value fmt v = Fmt.string fmt (Z.to_string v)
