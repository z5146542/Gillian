(** The instance's symbolic memory: the CSE block-tree stack ([CSE_C]) as a
    Gillian state model. *)

include
  Gillian.Combinators.MyMonadicSMemory.Make
    (CSE_C.MonadicSMemory_Base)
    (CSE_C.MyInitData)
