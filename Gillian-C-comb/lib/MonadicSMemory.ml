(** The stack ([Comb_C]) behind Gillian-C's interface: the same actions and
    predicates with the same arguments, and above the map what Gillian-C decides
    there. Line numbers are those of [Gillian-C/lib/MonadicSMemory.ml].

    - A location that the path does not resolve is an error of an action and of
      a consume (56-57).
    - An empty window is emp: consuming it gives the permission [Freeable] and
      the empty content, producing it does nothing (180, 192, 219, 230). A move
      of size zero does nothing (268).
    - A store's value is read before its location is resolved (468).
    - [mem_setZeros] is the produce of zeros (761-763).
    - The definition of a global is asked for by a location alone (640-653).
    - A failure is recovered from by unfolding on the locations the operation
      names (843-852). In bi-abduction a location that the path does not resolve
      is given a fresh one (898-901). *)

open Gil_syntax
open Monadic
open Cse_memory.Cse_states
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module Recovery_tactic = Gillian.General.Recovery_tactic
module Stack = Comb_C.Stack
module SVal = Cgil_lib.MonadicSVal
module SVArr = SVal.SVArray
module Fix = Gillian.Combinators.Fix

module Base = struct
  include Stack

  type err_t =
    | Invalid_location of Expr.t
    | At of { locations : Expr.t list; err : Stack.err_t }
  [@@deriving show, yojson]

  type action = Set_zeros | Act of Stack.action

  let action_from_str = function
    | "mem_setZeros" -> Some Set_zeros
    | name -> Option.map (fun a -> Act a) (Stack.action_from_str name)

  let action_to_str = function
    | Set_zeros -> "mem_setZeros"
    | Act a -> Stack.action_to_str a

  let list_actions () =
    (Set_zeros, [ "loc"; "low"; "high"; "permission" ], [])
    :: List.map
         (fun (a, ins, outs) -> (Act a, ins, outs))
         (Stack.list_actions ())

  (* 56-57 *)
  let located loc k =
    let open Delayed.Syntax in
    let* name = Delayed.resolve_loc loc in
    match name with
    | Some name -> k (Expr.loc_from_loc_name name)
    | None -> DR.error (Invalid_location loc)

  let at locations r = DR.map_error r (fun err -> At { locations; err })

  let produce pred s args =
    let is_empty =
      match (pred_to_str pred, args) with
      | "mem_array", _ :: _ :: size :: _ -> Expr.Infix.(size <= Expr.int 0)
      | ("mem_hole" | "mem_zeros"), _ :: low :: high :: _ ->
          Expr.Infix.(high <= low)
      | _ -> Expr.false_
    in
    if%sat is_empty then Delayed.return s else produce pred s args

  let invalid_call name args =
    Fmt.failwith "Invalid call to %s : %a" name (Fmt.Dump.list Expr.pp) args

  (* 640-653 *)
  let defined_global args =
    match args with
    | [ (Expr.Lit (Loc loc) | ALoc loc | LVar loc) ] ->
        if Comb_C.Init_data.defines loc then Some (Expr.Lit (Loc loc))
        else if !Gillian.Utils.Config.under_approximation then None
        else Fmt.failwith "genv_getdef: couldn't find %s" loc
    | _ -> invalid_call "genv_getdef" args

  let execute_stack_action action s args =
    let open Delayed.Syntax in
    let run args locations = at locations (execute_action action s args) in
    match (Stack.action_to_str action, args) with
    | "mem_load", chunk :: loc :: rest ->
        located loc @@ fun loc -> run (chunk :: loc :: rest) [ loc ]
    | "mem_store", [ chunk; loc; ofs; value ] ->
        let* sval = SVal.of_gil_expr_exn value in
        let value, _ = Cgil_lib.SVal.to_gil_expr sval in
        located loc @@ fun loc -> run [ chunk; loc; ofs; value ] [ loc ]
    | ( ("mem_free" | "mem_weakvalidpointer" | "mem_getcurperm" | "mem_dropperm"),
        loc :: rest ) -> located loc @@ fun loc -> run (loc :: rest) [ loc ]
    | "genv_getdef", _ -> (
        match defined_global args with
        | Some loc -> run [ loc ] []
        | None -> Delayed.vanish ())
    | "mem_move", [ dst; dst_ofs; src; src_ofs; size ] ->
        if%sat Expr.Infix.(size == Expr.int 0) then DR.ok (s, [])
        else
          located dst @@ fun dst ->
          located src @@ fun src ->
          run [ dst; dst_ofs; src; src_ofs; size ] [ dst; src ]
    | _ -> run args []

  let zeros = Option.get (Stack.pred_from_str "mem_zeros")

  let execute_action action s args =
    match (action, args) with
    | Act action, _ -> execute_stack_action action s args
    | Set_zeros, [ _; _; _; _ ] ->
        let open Delayed.Syntax in
        let* s = produce zeros s args in
        DR.ok (s, [])
    | Set_zeros, _ -> invalid_call "mem_setZeros" args

  let freeable =
    Expr.string
      (Cgil_lib.ValueTranslation.string_of_permission Cgil_lib.Perm.Freeable)

  let consume pred s ins =
    let open Delayed.Syntax in
    let run loc rest = at [ loc ] (consume pred s (loc :: rest)) in
    match (pred_to_str pred, ins) with
    | "mem_array", [ loc; ofs; size; (Expr.Lit (String chunk) as chunk_e) ] ->
        located loc @@ fun loc ->
        if%sat Expr.Infix.(size <= Expr.int 0) then
          let chunk = Cgil_lib.ValueTranslation.chunk_of_string chunk in
          let range =
            Cgil_lib.SHeapTree.Range.of_low_chunk_and_size ofs chunk size
          in
          let* values = SVArr.to_gil_expr ~chunk ~range SVArr.empty in
          DR.ok (s, [ values; freeable ])
        else
          let* size = Delayed.reduce size in
          run loc [ ofs; size; chunk_e ]
    | ("mem_hole" | "mem_zeros"), [ loc; low; high ] ->
        located loc @@ fun loc ->
        if%sat Expr.Infix.(high <= low) then DR.ok (s, [ freeable ])
        else run loc [ low; high ]
    | ("mem_single" | "mem_bounds" | "mem_freed"), loc :: rest ->
        located loc @@ fun loc -> run loc rest
    | _ -> at [] (consume pred s ins)

  (* 860-865 *)
  let can_fix = function
    | Invalid_location _ -> true
    | At { err; _ } -> Stack.can_fix err

  (* 865-985. A fix ([Fix.t]) has no atom for a fact, so the equality is the
     typing of a formula at [BooleanType], which [get_fixes] below reads back. *)
  let get_fixes = function
    | Invalid_location loc ->
        let fresh = Expr.ALoc (ALoc.alloc ()) in
        [ [ Fix.types [ (BinOp (fresh, Equal, loc), Type.BooleanType) ] ] ]
    | At { err; _ } -> Stack.get_fixes err

  (* 843-852 *)
  let get_recovery_tactic _ err =
    Recovery_tactic.try_unfold
      (match err with
      | Invalid_location e ->
          List.map (fun x -> Expr.LVar x) (SS.elements (Expr.lvars e))
      | At { locations; _ } -> locations)
end

include Gillian.Combinators.MyMonadicSMemory.Make (Base) (Comb_C.Init_data)

let get_fixes err =
  List.map
    (List.map (function
      | Asrt.Types [ ((BinOp (_, Equal, _) as fact), Type.BooleanType) ] ->
          Asrt.Pure fact
      | atom -> atom))
    (get_fixes err)

(* 858 *)
let get_failing_constraint _ = Expr.true_

(* 396-403 *)
let sure_is_nonempty ((mem, _) : t) = Comb_C.Memory.sure_is_nonempty mem
