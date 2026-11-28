(** The instance's symbolic memory: the CSE block-tree stack ([CSE_C]) as a
    Gillian state model. *)

include
  Gillian.Combinators.MyMonadicSMemory.Make
    (CSE_C.MonadicSMemory_Base)
    (CSE_C.MyInitData)

(** The engine asks for the constraint that made a memory error, only to print a
    model of it when an [assert] or an invariant fails. The memory names none,
    as Gillian-C's does ([Gillian-C/lib/MonadicSMemory.ml:858]). *)
let get_failing_constraint _ = Gil_syntax.Expr.true_

(** Whether the memory surely holds something the program allocated: the leak
    check's test ([CseMemory.sure_is_nonempty]). The global environment beside
    it holds no memory. *)
let sure_is_nonempty ((mem, _) : t) = CSE_C.Memory.sure_is_nonempty mem
