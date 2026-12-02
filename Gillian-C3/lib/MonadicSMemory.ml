(** The instance's symbolic memory: the CSE block-tree stack ([CSE_C]) as a
    Gillian state model. *)

open Gil_syntax

include
  Gillian.Combinators.MyMonadicSMemory.Make
    (CSE_C.MonadicSMemory_Base)
    (CSE_C.MyInitData)

(** A memory error's fixes as the engine produces them. A fix's facts arrive as
    typings of formulas at [BooleanType] ([CseMemory.get_fixes],
    [BlockTree.get_fixes]), since a fix ([Fix.t]) has no atom for a fact; here
    each becomes the fact itself. *)
let get_fixes e =
  let is_var = function
    | Expr.LVar _ | Expr.ALoc _ | Expr.PVar _ -> true
    | _ -> false
  in
  List.map
    (List.concat_map (function
      | Asrt.Types tys -> (
          let facts, tys =
            List.partition_map
              (function
                | e, Type.BooleanType when not (is_var e) -> Left (Asrt.Pure e)
                | ty -> Right ty)
              tys
          in
          match tys with
          | [] -> facts
          | _ -> facts @ [ Asrt.Types tys ])
      | a -> [ a ]))
    (get_fixes e)

(** The engine asks for the constraint that made a memory error, only to print a
    model of it when an [assert] or an invariant fails. The memory names none,
    as Gillian-C's does ([Gillian-C/lib/MonadicSMemory.ml:858]). *)
let get_failing_constraint _ = Expr.true_

(** Whether the memory surely holds something the program allocated: the leak
    check's test ([CseMemory.sure_is_nonempty]). The global environment beside
    it holds no memory. *)
let sure_is_nonempty ((mem, _) : t) = CSE_C.Memory.sure_is_nonempty mem
