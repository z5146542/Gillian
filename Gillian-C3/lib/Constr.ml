open Gil_syntax

(** The memory's core predicates, as the CSE stack names them. A window
    predicate carries no permission: a block's permission is its own predicate,
    [perm], stated once for the block. A block starts at 0, so its bound is one
    number. *)
module Core = struct
  let pred ga ins outs =
    let ga_name = LActions.str_ga ga in
    Asrt.CorePred (ga_name, ins, outs)

  let chunk_lit chunk =
    Expr.Lit (String (ValueTranslation.string_of_chunk chunk))

  let single ~loc ~ofs ~chunk ~sval =
    pred Single [ loc; ofs; chunk_lit chunk ] [ sval ]

  let array ~loc ~ofs ~chunk ~size ~sval_arr =
    pred Array [ loc; ofs; size; chunk_lit chunk ] [ sval_arr ]

  let hole ~loc ~low ~high = pred Hole [ loc; low; high ] []
  let zeros ~loc ~low ~high = pred Zeros [ loc; low; high ] []
  let bounds ~loc ~size = pred Bounds [ loc ] [ size ]

  (** The block's permission level, from 0 ([Nonempty]) to 3 ([Freeable]). *)
  let perm ~loc ~level = Asrt.CorePred ("mem_perm", [ loc ], [ level ])

  let freed ~loc = pred Freed [ loc ] []
end

module Others = struct
  open CConstants

  (* Applications are built flat: [Prog.resolve_pred_ins_outs] derives the
     in/out split from the runtime predicate definition, so no split needs to
     be restated (nor kept in sync) here. *)
  let pred name args = Asrt.pred name args []

  (* [i__malloced] is declared with a different in/out split depending on the
     architecture -- [(p; bytes)] in 64-bit, [(p, bytes;)] in 32-bit -- which
     the flat form is simply indifferent to. *)
  let malloced_pred p bytes = pred Internal_Predicates.malloced [ p; bytes ]
  let malloced_abst ~ptr ~total_size = malloced_pred ptr total_size

  let malloced ~ptr ~total_size =
    let loc, ofs = ptr in
    let size = Expr.int_z total_size in
    malloced_pred (Expr.list [ loc; ofs ]) size

  let perm ~ptr ~level = pred Internal_Predicates.perm [ ptr; level ]

  let zeros_ptr_size ~ptr ~size =
    pred Internal_Predicates.zeros_ptr_size [ ptr; size ]

  let undefs_ptr_size ~ptr ~size =
    pred Internal_Predicates.undefs_ptr_size [ ptr; size ]

  let array_ptr ~ptr ~chunk ~size ~content =
    let chunk_str = Expr.string (Chunk.to_string chunk) in
    pred Internal_Predicates.array_ptr [ ptr; size; chunk_str; content ]

  (** An array whose content is stated in the class [{{ "int" }}]: every element
      an integer in the chunk's range, none undefined. *)
  let array_ptr_def ~ptr ~chunk ~size ~content =
    let chunk_str = Expr.string (Chunk.to_string chunk) in
    pred Internal_Predicates.array_ptr_def [ ptr; size; chunk_str; content ]

  (** An array of bytes whose content is stated in the class [{{ "ptr" }}]:
      every element a fragment of a pointer. *)
  let array_ptr_frags ~ptr ~chunk ~size ~content =
    let chunk_str = Expr.string (Chunk.to_string chunk) in
    pred Internal_Predicates.array_ptr_frags [ ptr; size; chunk_str; content ]

  (** Bytes [\[from, upto)] of [value] at the chunk, the first at [ptr]. *)
  let part_ptr ~ptr ~chunk ~from ~upto ~value =
    let chunk_str = Expr.string (Chunk.to_string chunk) in
    pred Internal_Predicates.part_ptr [ ptr; chunk_str; from; upto; value ]

  let ptr_add ~ptr ~to_add ~res =
    pred Internal_Predicates.ptr_add [ ptr; to_add; res ]
end
