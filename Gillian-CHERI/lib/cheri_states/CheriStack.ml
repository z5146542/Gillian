(** The capability layers as a state model ([CheriStack.v], [Cheri_Layers]): the
    checks ([CheriAuthorise], [CheriFree]) over the tags ([CheriTags]), in the
    place of the actions of the memory below, whose names they take. The state
    and the resources are the memory's. *)

open Gil_syntax
open Monadic
module DR = Delayed_result
module Recovery_tactic = Gillian.General.Recovery_tactic

module Make (M : Gillian.Combinators.MyMonadicSMemory.S) = struct
  include M

  (** The memory's actions, found by name *)
  module Below = struct
    type t = M.t

    type err_t =
      | Memory of M.err_t
      | Uncovered_move
          (** The memory's move keeps every tag, wherever it takes it. *)
    [@@deriving show, yojson]

    let act name s args =
      match M.action_from_str name with
      | Some a -> DR.map_error (M.execute_action a s args) (fun e -> Memory e)
      | None -> Fmt.failwith "CheriStack: the memory below has no %s" name

    let block_and_offset ptr = [ Expr.list_nth ptr 0; Expr.list_nth ptr 1 ]

    (** The move that keeps tags is the memory's where it takes whole places to
        whole places ([CheriMoveEntry.v] [store_placed], [clear]): there no tag
        changes. No other move is run. *)
    let move s dst src n =
      let whole e = Cse_states.ByteArith.aligned e CheriConfig.cap_chunk in
      CheriActions.Fast.branch_on
        Expr.Infix.(
          whole (Expr.list_nth dst 1) && whole (Expr.list_nth src 1) && whole n)
        ~then_:(fun () ->
          act "move" s (block_and_offset dst @ block_and_offset src @ [ n ]))
        ~else_:(fun () -> DR.error Uncovered_move)

    let run (a : Actions.block_action) s args =
      let open DR.Syntax in
      match (a, args) with
      | Load, [ ptr; ch ] -> act "load" s (ch :: block_and_offset ptr)
      | Store, [ ptr; v; ch ] ->
          act "store" s ((ch :: block_and_offset ptr) @ [ v ])
      | Alloc, [ size ] -> (
          let++ s, outs = act "alloc" s [ size ] in
          ( s,
            match outs with
            | [ loc ] -> [ Expr.EList [ loc; Expr.zero_i ] ]
            | outs -> outs ))
      | Free, [ ptr ] -> act "free" s [ Expr.list_nth ptr 0 ]
      | Valid, [ ptr; Expr.Lit (Bool weak) ] ->
          act
            (if weak then "weakvalidpointer" else "validpointer")
            s (block_and_offset ptr)
      | Move Keep, [ dst; src; n ] -> move s dst src n
      | Move _, [ _; _; _ ] -> DR.error Uncovered_move
      | _ -> Fmt.failwith "CheriStack: a wrong call to the memory below"
  end

  module Tagged = CheriTags.Make (Below)
  module Checks = CheriAuthorise.Make (Tagged)
  module Frees = CheriFree.Make (Tagged)

  (** The memory's validity test is not offered: a pointer is asked for its
      validity by [free] alone. *)
  type action =
    | Layer of Actions.freeing_action
    | No_validity
    | Operation of Actions.operation

  type err_t = Tagged.err_t CheriActions.failure [@@deriving yojson]

  (** An error of the memory prints as the memory's. *)
  let pp_err_t fmt : err_t -> unit = function
    | Refused err -> Fmt.string fmt err
    | Abort why -> Fmt.pf fmt "not covered: %s" why
    | Below Uncovered_move ->
        Fmt.string fmt "not covered: a move that may change a tag"
    | Below (Memory e) -> M.pp_err_t fmt e

  let show_err_t = Fmt.to_to_string pp_err_t

  let list_actions () =
    [
      (Layer (Checked Checked_alloc), [ "size" ], [ "capability" ]);
      (Layer (Checked Checked_load), [ "address"; "chunk" ], [ "value" ]);
      (Layer (Checked Checked_store), [ "address"; "value"; "chunk" ], []);
      (Layer (Checked Checked_move), [ "destination"; "source"; "size" ], []);
      (Layer Checked_free, [ "address" ], [ "capability" ]);
    ]

  let action_from_str = function
    | "validpointer" | "weakvalidpointer" -> Some No_validity
    | name -> (
        match Actions.(named freeing) name with
        | Some a -> Some (Layer a)
        | None ->
            Option.map
              (fun op -> Operation op)
              (Actions.(named operations) name))

  let action_to_str = function
    | Layer a -> Actions.(name_in freeing) a
    | No_validity -> "validpointer"
    | Operation op -> Actions.(name_in operations) op

  (** [Cheri_Free.sprogram], on the memory's forms of the values *)
  let step (a : Actions.freeing_action) s args =
    match (a, args) with
    | Checked a, _ -> Checks.execute a s args
    | Checked_free, [ v ] -> Frees.free s v
    | Checked_free, _ -> CheriActions.refuse "Type"

  (** The same, on a program's *)
  let step_crossed (a : Actions.freeing_action) s args =
    let open Delayed.Syntax in
    let open CheriOperations in
    let crossed args = Delayed.all (List.map to_memory args) in
    let answers_cap r =
      let* r = r in
      match r with
      | Ok (s, [ v ]) -> Delayed.map (of_memory v) (fun v -> Ok (s, [ v ]))
      | r -> Delayed.return r
    in
    match (a, args) with
    | Checked Checked_load, [ addr; ch ] ->
        let ch = chunk_of_program ch in
        let* addr = to_memory addr in
        let r = step a s [ addr; ch ] in
        if is_cap_chunk ch then answers_cap r else r
    | Checked Checked_store, [ addr; v; ch ] ->
        let* args = crossed [ addr; v ] in
        step a s (args @ [ chunk_of_program ch ])
    | (Checked Checked_alloc | Checked_free), _ ->
        let* args = crossed args in
        answers_cap (step a s args)
    | _ ->
        let* args = crossed args in
        step a s args

  let execute_action (a : action) s args =
    match a with
    | Layer a -> step_crossed a s args
    | No_validity -> DR.error (CheriActions.Abort "no validity query")
    | Operation op ->
        DR.map (CheriOperations.execute op args) (fun outs -> (s, outs))

  let consume p s ins : (t * Expr.t list, err_t) result Delayed.t =
    DR.map_error (M.consume p s ins) (fun e ->
        CheriActions.Below (Below.Memory e))

  let can_fix : err_t -> bool = function
    | Below (Memory e) -> M.can_fix e
    | Below Uncovered_move | Refused _ | Abort _ -> false

  let get_fixes : err_t -> M.pred Gillian.Combinators.Fix.t list = function
    | Below (Memory e) -> M.get_fixes e
    | Below Uncovered_move | Refused _ | Abort _ -> []

  let get_recovery_tactic s : err_t -> Expr.t Recovery_tactic.t = function
    | Below (Memory e) -> M.get_recovery_tactic s e
    | Below Uncovered_move | Refused _ | Abort _ -> Recovery_tactic.none
end
