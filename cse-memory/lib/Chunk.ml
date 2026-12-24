type t =
  | Mint8signed
  | Mint8unsigned
  | Mint16signed
  | Mint16unsigned
  | Mint32
  | Mint64
  | Mfloat32
  | Mfloat64
  | Mptr
  | Mcap of int  (** a capability, of that many bytes *)
[@@deriving eq, yojson]

(** The chunk that ["cap16"], ["cap32"] and so on name: a width is 16 bytes
    times a power of two ([CheriConfig.v] [Cap_Width]). *)
let cap_of_string str =
  match Scanf.sscanf_opt str "cap%d%!" Fun.id with
  | Some w when w >= 16 && w land (w - 1) = 0 && "cap" ^ string_of_int w = str
    -> Some (Mcap w)
  | _ -> None

let of_string = function
  | "int8signed" -> Mint8signed
  | "int8unsigned" -> Mint8unsigned
  | "int16signed" -> Mint16signed
  | "int16unsigned" -> Mint16unsigned
  | "int32" -> Mint32
  | "int64" -> Mint64
  | "float32" -> Mfloat32
  | "float64" -> Mfloat64
  | "ptr" -> Mptr
  | str -> (
      match cap_of_string str with
      | Some c -> c
      | None -> failwith ("unknown chunk : " ^ str))

let to_string = function
  | Mint8signed -> "int8signed"
  | Mint8unsigned -> "int8unsigned"
  | Mint16signed -> "int16signed"
  | Mint16unsigned -> "int16unsigned"
  | Mint32 -> "int32"
  | Mint64 -> "int64"
  | Mfloat32 -> "float32"
  | Mfloat64 -> "float64"
  | Mptr -> "ptr"
  | Mcap w -> "cap" ^ string_of_int w

let pp fmt chunk = Fmt.pf fmt "%s" (to_string chunk)

(** In bytes. A pointer is 64 bits wide. *)
let size = function
  | Mint8signed | Mint8unsigned -> 1
  | Mint16signed | Mint16unsigned -> 2
  | Mint32 | Mfloat32 -> 4
  | Mint64 | Mfloat64 | Mptr -> 8
  | Mcap w -> w

let ptr = Mptr
