open Compcert
module Literal = Gillian.Gil_syntax.Literal
open CConstants

let true_name id =
  let str = Camlcoq.extern_atom id in
  if str.[0] = '$' then Prefix.uvar ^ String.sub str 1 (String.length str - 1)
  else str

(* Exact conversions between CompCert's binary integers and Zarith's, at any
   width: a 64-bit value does not fit OCaml's native [int]. *)
let rec positive_of_z z =
  if Z.equal z Z.one then BinNums.Coq_xH
  else
    let p = positive_of_z (Z.shift_right z 1) in
    if Z.is_even z then BinNums.Coq_xO p else BinNums.Coq_xI p

let rec z_of_positive = function
  | BinNums.Coq_xH -> Z.one
  | BinNums.Coq_xO p -> Z.shift_left (z_of_positive p) 1
  | BinNums.Coq_xI p -> Z.succ (Z.shift_left (z_of_positive p) 1)

let z_of_int z =
  match Z.sign z with
  | 0 -> BinNums.Z0
  | 1 -> BinNums.Zpos (positive_of_z z)
  | _ -> BinNums.Zneg (positive_of_z (Z.neg z))

let int_of_z = function
  | BinNums.Z0 -> Z.zero
  | BinNums.Zpos p -> z_of_positive p
  | BinNums.Zneg p -> Z.neg (z_of_positive p)

(* A C integer is held as the signed representative of its [bits]-bit word
   ([Int.signed], [Int64.signed]); CompCert's [intval] is the unsigned one. *)
let signed_of_unsigned bits z =
  if Z.geq z (Z.shift_left Z.one (bits - 1)) then
    Z.sub z (Z.shift_left Z.one bits)
  else z

let unsigned_of_signed bits z = Z.erem z (Z.shift_left Z.one bits)
let string_of_chunk = Chunk.to_string
let chunk_of_string = Chunk.of_string

let loc_name_of_block block =
  let int_block = Camlcoq.P.to_int block in
  let string_block = string_of_int int_block in
  Prefix.loc ^ string_block

let block_of_loc_name loc_name =
  let size_int = String.length loc_name - 2 in
  let string_block = String.sub loc_name 2 size_int in
  let int_block = int_of_string string_block in
  Camlcoq.P.of_int int_block

let compcert_size_of_gil = z_of_int
let gil_size_of_compcert = int_of_z

let compcert_of_gil gil_value =
  let open Literal in
  let open Values in
  match gil_value with
  | Undefined -> Vundef
  | LList [ String typ; Int ocaml_int ] when String.equal typ VTypes.int_type ->
      let coq_int = z_of_int (unsigned_of_signed 32 ocaml_int) in
      Vint coq_int
  | LList [ String typ; Num ocaml_float ]
    when String.equal typ VTypes.float_type ->
      let coq_float = Camlcoq.coqfloat_of_camlfloat ocaml_float in
      Vfloat coq_float
  | LList [ String typ; Num ocaml_float ]
    when String.equal typ VTypes.single_type ->
      let coq_float = Camlcoq.coqfloat_of_camlfloat ocaml_float in
      Vsingle coq_float
  | LList [ String typ; Int ocaml_int ] when String.equal typ VTypes.long_type
    ->
      let coq_int = z_of_int (unsigned_of_signed 64 ocaml_int) in
      Vlong coq_int
  | LList [ Loc loc; Int ocaml_ofs ] ->
      let block = block_of_loc_name loc in
      let ptrofs = z_of_int ocaml_ofs in
      Vptr (block, ptrofs)
  | _ ->
      failwith
        (Format.asprintf "Invalid serialization of value : %a" pp gil_value)

let gil_of_compcert compcert_value =
  let open Literal in
  let open Values in
  match compcert_value with
  | Vundef -> Undefined
  | Vint i ->
      let ocaml_int = signed_of_unsigned 32 (int_of_z i) in
      LList [ String VTypes.int_type; Int ocaml_int ]
  | Vfloat f ->
      let ocaml_float = Camlcoq.camlfloat_of_coqfloat f in
      LList [ String VTypes.float_type; Num ocaml_float ]
  | Vsingle f32 ->
      let ocaml_float = Camlcoq.camlfloat_of_coqfloat32 f32 in
      LList [ String VTypes.single_type; Num ocaml_float ]
  | Vlong i64 ->
      let ocaml_int = signed_of_unsigned 64 (int_of_z i64) in
      LList [ String VTypes.long_type; Int ocaml_int ]
  | Vptr (block, ptrofs) ->
      let loc = loc_name_of_block block in
      let ocaml_ofs = int_of_z ptrofs in
      LList [ Loc loc; Int ocaml_ofs ]

let string_of_permission perm =
  let open Compcert.Memtype in
  match perm with
  | Freeable -> "Freeable"
  | Writable -> "Writable"
  | Readable -> "Readable"
  | Nonempty -> "Nonempty"

let permission_of_string str =
  let open Compcert.Memtype in
  match str with
  | "Freeable" -> Freeable
  | "Writable" -> Writable
  | "Readable" -> Readable
  | "Nonempty" -> Nonempty
  | _ -> failwith ("Unkown permission : " ^ str)

let permission_opt_of_string str =
  try Some (permission_of_string str)
  with Failure _ ->
    if String.equal "None" str then None
    else failwith ("Unkown optional permission : " ^ str)

let string_of_permission_opt p_opt =
  match p_opt with
  | None -> "None"
  | Some p -> string_of_permission p

let compcert_block_of_gil gil_block =
  let open Gillian.Gil_syntax.Literal in
  match gil_block with
  | LList [ Loc l; Int low; Int high ] ->
      ((block_of_loc_name l, z_of_int low), z_of_int high)
  | _ -> failwith (Format.asprintf "Invalid block to free : %a" pp gil_block)

let gil_init_data init_data =
  let open Literal in
  let oint n = Int (int_of_z n) in
  let open Compcert.AST in
  match init_data with
  | Init_int8 n -> LList [ String "int8"; oint n ]
  | Init_int16 n -> LList [ String "int16"; oint n ]
  | Init_int32 n -> LList [ String "int32"; oint n ]
  | Init_int64 n -> LList [ String "int64"; oint n ]
  | Init_float32 n ->
      LList [ String "float32"; Num (Camlcoq.camlfloat_of_coqfloat32 n) ]
  | Init_float64 n ->
      LList [ String "float64"; Num (Camlcoq.camlfloat_of_coqfloat n) ]
  | Init_space n -> LList [ String "space"; oint n ]
  | Init_addrof (sym, ofs) ->
      (* The symbol's location. The compiler renames it with the symbol where
         the symbol has file scope ([CParserAndCompiler.mangle_cmd]). *)
      LList
        [
          String "addrof";
          Loc (Global_env.location_of_symbol (true_name sym));
          oint ofs;
        ]
