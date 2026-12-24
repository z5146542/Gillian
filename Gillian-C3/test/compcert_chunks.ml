(* The sizes the memory gives its chunks (Chunk.size) are CompCert's, the pointer
   chunk's at CompCert's pointer width. *)

module Chunk = Cse_memory.Chunk

let chunks : (Chunk.t * Compcert.AST.memory_chunk) list =
  [
    (Mint8signed, Mint8signed);
    (Mint8unsigned, Mint8unsigned);
    (Mint16signed, Mint16signed);
    (Mint16unsigned, Mint16unsigned);
    (Mint32, Mint32);
    (Mint64, Mint64);
    (Mfloat32, Mfloat32);
    (Mfloat64, Mfloat64);
    (Mptr, if Compcert.Archi.ptr64 then Mint64 else Mint32);
  ]

let () =
  List.iter
    (fun (chunk, compcert) ->
      let size = Compcert.Memdata.size_chunk compcert in
      if Chunk.size chunk <> Compcert.Camlcoq.Z.to_int size then
        Fmt.failwith "the size of %a is not CompCert's" Chunk.pp chunk)
    chunks;
  Fmt.pr "%d chunks have CompCert's sizes@." (List.length chunks)
