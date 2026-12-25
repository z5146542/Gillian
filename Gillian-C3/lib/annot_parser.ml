(* The grammar of annotations in C, where NULL is the integer 0 of a pointer's size *)
include Cse_annotations.Annot_parser.Make (struct
  open CLogic

  let null =
    if Compcert.Archi.ptr64 then CSVal.Slong (Int Z.zero)
    else CSVal.Sint (Int Z.zero)
end)
