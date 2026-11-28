(** The whole memory: blocks under Gillian's map, the actions added above the
    map, and the pointer boundary facing Gillian-C's runtime.

    - The map is Gillian's [OpenPMap] over locations, in the place of CSE's
      [map_mm] ([theories/Combinators/Map.v]): an absent location reads as an
      absent entry, and an entry that becomes empty is dropped.
    - Allocation is an added action rather than the map's own: CSE's allocation
      branches on whether the size is zero ([BlockTree.v] [sinit_rel]), which
      the map's [instantiate] cannot do. It takes a fresh abstract location; CSE
      allocates at any key the map does not hold ([ShapedMemory.v] [SME_new]).
    - The move is CSE's ([MoveAdder.v], [ShapedMemory.v] [move_step]): a size of
      zero succeeds before anything is looked up; otherwise the source window is
      loaded (at least [Readable]) and stored into the destination (at least
      [Writable]), and only the destination is written back.
    - A global is allocated at the location the compiler names it by, holding
      zeros, as Gillian-C's [prod_zeros] initialises one; a function, when
      Gillian-C's [--allocated-functions] is set, gets a block of one undefined
      byte at level 0 ([GLOBAL_REFACTOR_DESIGN.md] §4.1, Gillian-C's
      [allocate_function]).
    - The boundary ([PointerAllocMap.v], [Pointer_Address]): every offset, an
      allocation's size, the move's size and a stored pointer's offset are taken
      modulo 2^64, as CompCert's [Ptrofs] does, and the wrap is left out where
      the path admits no value outside [\[0, 2^64)]. Gillian-C passes a pointer
      as a location and an offset, so the location is the map's index and needs
      no translation. The arguments are reordered from Gillian-C's runtime's to
      the block's, and the index the map returns in front of an action's results
      is dropped, as the C stack does ([C.ml]). *)

open Gil_syntax
open Monadic
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module Combinators = Gillian.Combinators
module PMap = Combinators.PMap
module Fix = Combinators.Fix
module Recovery_tactic = Gillian.General.Recovery_tactic

let modulus = Z.shift_left Z.one 64
let modulus_e = Expr.int_z modulus

(** Whether the path admits a value of [e] outside [\[0, 2^64)]: a
    satisfiability check of the range's negation, as the runtime's [EXTERN_wrap]
    makes ([External.ml]). It adds nothing to the path. The solver consults only
    the facts connected to [e] through shared variables, so a path made false by
    other facts answers from [e]'s own bounds. An entailment would simplify the
    whole path and answer no where it finds the path false, as it does on a case
    an unfold produces against the path before dropping it; the offsets of that
    case would be wrapped, and no comparison of the tree over them reduces
    without the solver. Where the solver cannot decide, the value may leave the
    range. *)
let may_leave_range (e : Expr.t) : bool Delayed.t =
  let outside = Expr.Infix.(not (Expr.zero_i <= e && e < modulus_e)) in
  Delayed.of_resolver (fun ~curr_pc ->
      try Delayed.resolve ~curr_pc (Delayed.check_sat outside)
      with Smt.SMT_unknown | Engine.Reduction.ReductionException _ ->
        Delayed.resolve ~curr_pc (Delayed.return true))

(** [ptrofs_z] ([PointerAllocMap.v]): the value modulo 2^64, in [\[0, 2^64)]. A
    symbolic value is wrapped only where the path admits a value outside that
    range; the wrap is written so that it is non-negative under a truncating
    modulus too. *)
let wrap (e : Expr.t) : Expr.t Delayed.t =
  let open Delayed.Syntax in
  match e with
  | Expr.Lit (Int z) -> Delayed.return (Expr.int_z (Z.erem z modulus))
  | _ ->
      let+ may_leave = may_leave_range e in
      if may_leave then
        Expr.Infix.(Expr.imod (Expr.imod e modulus_e + modulus_e) modulus_e)
      else e

let is_loc = function
  | Expr.Lit (Loc _) | Expr.ALoc _ -> true
  | _ -> false

(** [norm_val] ([PointerAllocMap.v]): a pointer crossing inward as a value keeps
    its location and has its offset wrapped; any other value passes through.
    Gillian-C's pointer is [{{ loc, ofs }}]; its other values are
    [{{ "type", n }}] or literals. A value whose form does not tell branches on
    whether it is a pointer ([snorm_val]'s two rules). *)
let norm_val (v : Expr.t) : Expr.t Delayed.t =
  let open Delayed.Syntax in
  let open Expr.Infix in
  let ptr l o =
    let+ o' = wrap o in
    if Expr.equal o o' then v else Expr.list [ l; o' ]
  in
  match v with
  | Expr.Lit (LList [ (Loc _ as l); Int o ]) ->
      Delayed.return (Expr.Lit (LList [ l; Int (Z.erem o modulus) ]))
  | Expr.EList [ l; o ] when is_loc l -> ptr l o
  | Expr.EList (Lit (String _) :: _) | Expr.Lit _ -> Delayed.return v
  | Expr.EList [ l; o ] ->
      if%sat Expr.typeof l == Expr.type_ ObjectType then ptr l o
      else Delayed.return v
  | Expr.EList _ -> Delayed.return v
  | _ ->
      let l = Expr.list_nth v 0 in
      if%sat
        Expr.typeof v == Expr.type_ ListType
        && Expr.list_length v == Expr.int 2
        && Expr.typeof l == Expr.type_ ObjectType
      then ptr l (Expr.list_nth v 1)
      else Delayed.return v

(** Gillian-C's permission names as levels ([ValueTranslation.v]
    [level_of_perm]). Anything else is passed on for [dropperm] to refuse. *)
let level_of_perm = function
  | Expr.Lit (String "Nonempty") -> Expr.int PermLayer.lvl_nonempty
  | Expr.Lit (String "Readable") -> Expr.int PermLayer.lvl_readable
  | Expr.Lit (String "Writable") -> Expr.int PermLayer.lvl_writable
  | Expr.Lit (String "Freeable") -> Expr.int PermLayer.lvl_freeable
  | e -> e

(** Where the global environment comes from: the init data the engine hands the
    memory. *)
module type GENV = sig
  val genv : unit -> Global_env.t
end

module Make_with
    (I_Cons : functor
      (S : Combinators.MyMonadicSMemory.S)
      -> PMap.PMapImpl with module Entry = S)
    (G : GENV)
    (E : FreeOverride.S) =
struct
  module Map = PMap.MakeOpen (I_Cons) (E)

  (* The map's representation, for walking its entries; [Map.t] is
     [I_Cons (E).t]. *)
  module Entries = I_Cons (E)

  module Addition = struct
    type t = Map.t
    type action = Alloc | Alloc_global | Move

    type err_t =
      | Map_err of Map.err_t
      | Alloc_args of Expr.t list
          (** an abort: a block spans [\[0, size)], so an allocation's low end
              is 0 *)
      | Alloc_global_held of Expr.t
          (** an abort: the location a global is allocated at is held *)
      | Move_args of Expr.t list  (** an error ([ME_err_args]) *)
      | Move_load of {
          loc : Expr.t;
          ofs : Expr.t;
          size : Expr.t;
          err : E.err_t;
        }  (** the source window failed ([ME_load]) *)
      | Move_store of {
          loc : Expr.t;
          ofs : Expr.t;
          size : Expr.t;
          err : E.err_t;
        }  (** the destination window failed ([ME_store]) *)
    [@@deriving show, yojson]

    let list_actions () =
      [
        (Alloc, [ "low"; "high" ], [ "loc" ]);
        (Alloc_global, [ "loc"; "size" ], []);
        (Move, [ "dst_loc"; "dst_ofs"; "src_loc"; "src_ofs"; "size" ], []);
      ]

    let action_from_str = function
      | "alloc" -> Some Alloc
      | "allocglobal" -> Some Alloc_global
      | "move" -> Some Move
      | _ -> None

    let action_to_str = function
      | Alloc -> "alloc"
      | Alloc_global -> "allocglobal"
      | Move -> "move"

    let map_get s loc = DR.map_error (Map.get s loc) (fun e -> Map_err e)

    (* [ShapedMemory.v] [map_step_at]'s [act_new] at a fresh location: the
       block at level 3 ([PermissionLayer.v] [cmm_init]) *)
    let alloc_size s size =
      let open Delayed.Syntax in
      let* size = wrap size in
      let* entry = E.alloc ~level:PermLayer.lvl_freeable ~size in
      let* idx = PMap.LocationIndex.make_fresh () in
      DR.ok (Map.set ~idx ~idx':idx entry s, [ idx ])

    let exec_alloc s args =
      match args with
      | [ low; high ] when Expr.is_concrete_zero_i low -> alloc_size s high
      | [ size ] -> alloc_size s size
      | _ -> DR.error (Alloc_args args)

    let exec_alloc_global s args =
      let open Delayed.Syntax in
      let open DR.Syntax in
      match args with
      | [ loc; size ] ->
          let** s, idx', entry = map_get s loc in
          if not (E.is_empty entry) then DR.error (Alloc_global_held loc)
          else
            let* size = wrap size in
            let* entry = E.alloc_zeroed ~size in
            DR.ok (Map.set ~idx:loc ~idx' entry s, [])
      | _ -> DR.error (Alloc_args args)

    (* [ShapedMemory.v] [move_step] *)
    let exec_move s args =
      let open Delayed.Syntax in
      let open DR.Syntax in
      match args with
      | [ dst_loc; dst_ofs; src_loc; src_ofs; size ] ->
          let* size = wrap size in
          let* dst_ofs = wrap dst_ofs in
          let* src_ofs = wrap src_ofs in
          if%sat Expr.Infix.(size == Expr.zero_i) then DR.ok (s, [])
          else
            let** s, src_loc', src = map_get s src_loc in
            let** window =
              DR.map_error
                (E.load_subtree src ~lo:src_ofs ~hi:Expr.Infix.(src_ofs + size))
                (fun err ->
                  Move_load { loc = src_loc'; ofs = src_ofs; size; err })
            in
            let** s, dst_loc', dst = map_get s dst_loc in
            let** dst' =
              DR.map_error (E.store_subtree dst ~lo:dst_ofs window) (fun err ->
                  Move_store { loc = dst_loc'; ofs = dst_ofs; size; err })
            in
            DR.ok (Map.set ~idx:dst_loc ~idx':dst_loc' dst' s, [])
      | _ -> DR.error (Move_args args)

    let[@inline] execute_action = function
      | Alloc -> exec_alloc
      | Alloc_global -> exec_alloc_global
      | Move -> exec_move

    let can_fix = function
      | Map_err e -> Map.can_fix e
      | Move_load { err; _ } | Move_store { err; _ } -> E.can_fix err
      | Alloc_args _ | Alloc_global_held _ | Move_args _ -> false

    let lift_fixes loc =
      Fix.map_corepred (fun (p, ins, outs) ->
          (E.pred_to_str p, loc :: ins, outs))

    let get_fixes = function
      | Map_err e ->
          Fix.map_corepred
            (fun (p, ins, outs) -> (Map.pred_to_str p, ins, outs))
            (Map.get_fixes e)
      | Move_load { loc; ofs; size; err } | Move_store { loc; ofs; size; err }
        ->
          lift_fixes loc
            (E.window_fixes err ~lo:ofs ~hi:Expr.Infix.(ofs + size))
      | Alloc_args _ | Alloc_global_held _ | Move_args _ -> []

    let get_recovery_tactic s = function
      | Map_err e -> Map.get_recovery_tactic s e
      | Move_load { loc; _ } | Move_store { loc; _ } ->
          Recovery_tactic.try_unfold [ loc ]
      | Alloc_args _ | Alloc_global_held _ | Move_args _ -> Recovery_tactic.none
  end

  include Combinators.ActionAdder.Make (Addition) (Map)

  (* The map's own allocation cannot branch; [alloc] is the added action. *)
  let action_from_str = function
    | "alloc" -> Some (AddedAct Addition.Alloc)
    | s -> action_from_str s

  let list_actions () =
    List.filter
      (function
        | BaseAct a, _, _ -> not (String.equal (Map.action_to_str a) "alloc")
        | AddedAct _, _, _ -> true)
      (list_actions ())

  (* A function's block: one undefined byte at level 0. Its allocation does not
     branch, since its size is a literal. *)
  let function_block () =
    let branches =
      Delayed.resolve ~curr_pc:(Pc.init ())
        (E.alloc ~level:PermLayer.lvl_nonempty ~size:Expr.one_i)
    in
    match branches with
    | [ b ] -> Branch.value b
    | _ -> failwith "CseMemory: a function's block did not allocate"

  let empty () =
    let m = Map.empty () in
    if not !Config.allocated_functions then m
    else
      String_map.fold
        (fun loc def acc ->
          match def with
          | Global_env.FunDef _ ->
              let idx = Expr.Lit (Loc loc) in
              Map.set ~idx ~idx':idx (function_block ()) acc
          | Global_env.GlobVar _ -> acc)
        (G.genv ()) m

  let in_genv genv = function
    | Expr.Lit (Loc loc) -> Option.is_some (Global_env.find_def genv loc)
    | _ -> false

  let is_function genv = function
    | Expr.Lit (Loc loc) -> (
        match Global_env.find_def genv loc with
        | Some (Global_env.FunDef _) -> true
        | Some (Global_env.GlobVar _) | None -> false)
    | _ -> false

  (** Some block holds something live, other than the blocks of the global
      environment, which live for the whole run (Gillian-C's [sure_is_nonempty],
      [Gillian-C/lib/MonadicSMemory.ml:396]). The leak check and the packaging
      of a wand ask it. *)
  let sure_is_nonempty s =
    let genv = G.genv () in
    Entries.fold
      (fun loc entry acc ->
        acc || not (in_genv genv loc || E.is_empty_or_freed entry))
      s false

  (** Every resource but those of function blocks, which every state holds from
      its start ([empty]) and the engine's cleared states keep: an exported
      state re-produced into a cleared one (a loop's frame) would otherwise
      produce them twice. Gillian-C leaves them out the same way
      ([Gillian-C/lib/MonadicSMemory.ml:790-799]). *)
  let assertions s =
    let genv = G.genv () in
    List.filter
      (fun (_, ins, _) ->
        match ins with
        | loc :: _ -> not (is_function genv loc)
        | [] -> true)
      (assertions s)

  (** {1 Locations}

      Gillian resolves a location through direct equalities alone
      ([Delayed.resolve_loc]). Where that fails, the map's index check and the
      value reader take a fresh location, which Gillian takes to differ from
      every other ([MyUtils.get_loc], [MonadicSVal.of_gil_expr]). A location
      that the path proves equal to a known one by other means, such as two
      descriptions of one pointer related through list equalities, would then be
      a second location, and the path false. So a location is first resolved
      here, by entailment, against the locations the map holds and the path
      names. The fresh location is left for what the path does not decide. Only
      an entailed equality is used, so no state is added or dropped. *)

  (* The map's keys and the locations the path condition names. *)
  let known_locations s : Expr.t list Delayed.t =
    let open Delayed.Syntax in
    let+ pc = Delayed.leak_pc_copy () in
    let add_locations acc f =
      let acc = SS.fold (fun a acc -> Expr.ALoc a :: acc) (Expr.alocs f) acc in
      SS.fold (fun l acc -> Expr.Lit (Loc l) :: acc) (Expr.clocs f) acc
    in
    let named = Engine.PFS.fold_left add_locations [] pc.Engine.Gpc.pfs in
    let keys = Entries.fold (fun k _ acc -> k :: acc) s [] in
    List.sort_uniq Expr.compare (keys @ named)

  let resolve_location s (e : Expr.t) : Expr.t Delayed.t =
    let open Delayed.Syntax in
    match e with
    | Expr.Lit _ | Expr.ALoc _ -> Delayed.return e
    | _ -> (
        let* resolved = Delayed.resolve_loc e in
        match resolved with
        | Some l -> Delayed.return (Expr.loc_from_loc_name l)
        | None ->
            let* candidates = known_locations s in
            let rec first = function
              | [] -> Delayed.return e
              | k :: rest ->
                  if%ent Expr.Infix.(e == k) then Delayed.return k
                  else first rest
            in
            first candidates)

  (* A pointer value's location, resolved as an index is. *)
  let resolve_pointer s (v : Expr.t) : Expr.t Delayed.t =
    let open Delayed.Syntax in
    match v with
    | Expr.EList [ l; o ] ->
        let+ l' = resolve_location s l in
        if Expr.equal l l' then v else Expr.EList [ l'; o ]
    | _ -> Delayed.return v

  let resolve_index s = function
    | loc :: rest ->
        let open Delayed.Syntax in
        let+ loc = resolve_location s loc in
        loc :: rest
    | [] -> Delayed.return []

  (* Gillian-C's runtime passes the chunk first and the location second
     ([internals.gil] [i__loadv], [i__storev]); the map takes the location
     first and the block the chunk next. *)
  let adapt_args name args =
    let open Delayed.Syntax in
    match (name, args) with
    | "load", chunk :: loc :: ofs :: rest ->
        let+ ofs = wrap ofs in
        loc :: chunk :: ofs :: rest
    | "store", chunk :: loc :: ofs :: v :: rest ->
        let* ofs = wrap ofs in
        let+ v = norm_val v in
        loc :: chunk :: ofs :: v :: rest
    | ("validpointer" | "weakvalidpointer"), loc :: ofs :: rest ->
        let+ ofs = wrap ofs in
        loc :: ofs :: rest
    | "dropperm", [ loc; perm ] -> Delayed.return [ loc; level_of_perm perm ]
    | _ -> Delayed.return args

  (* Every location an action names: the index of a block action, a stored
     pointer's location, and the move's two blocks. *)
  let resolve_action_args s a args =
    let open Delayed.Syntax in
    match (a, args) with
    | BaseAct _, loc :: chunk :: ofs :: v :: rest
      when String.equal (action_to_str a) "store" ->
        let* loc = resolve_location s loc in
        let+ v = resolve_pointer s v in
        loc :: chunk :: ofs :: v :: rest
    | BaseAct _, _ -> resolve_index s args
    | AddedAct Addition.Move, [ dst; dst_ofs; src; src_ofs; size ] ->
        let* dst = resolve_location s dst in
        let+ src = resolve_location s src in
        [ dst; dst_ofs; src; src_ofs; size ]
    | AddedAct _, _ -> Delayed.return args

  let[@inline] execute_action a s args =
    let open Delayed.Syntax in
    let* args = adapt_args (action_to_str a) args in
    let* args = resolve_action_args s a args in
    let+ r = execute_action a s args in
    match (a, r) with
    | BaseAct _, Ok (s', _ :: rest) -> Ok (s', rest)
    | _, r -> r

  (* A window resource's start crosses the boundary as an access offset does
     ([AllocMap.v] [SPR_addr], [SCR_addr]). *)
  let adapt_pred_args name args =
    let open Delayed.Syntax in
    match (name, args) with
    | ("single" | "array" | "hole" | "zeros"), loc :: ofs :: rest ->
        let+ ofs = wrap ofs in
        loc :: ofs :: rest
    | _ -> Delayed.return args

  let[@inline] consume p s ins =
    let open Delayed.Syntax in
    let* ins = adapt_pred_args (pred_to_str p) ins in
    let* ins = resolve_index s ins in
    consume p s ins

  let[@inline] produce p s args =
    let open Delayed.Syntax in
    let* args = adapt_pred_args (pred_to_str p) args in
    let* args = resolve_index s args in
    let* args =
      match (pred_to_str p, args) with
      | "single", [ loc; ofs; chunk; v ] ->
          let+ v = resolve_pointer s v in
          [ loc; ofs; chunk; v ]
      | _ -> Delayed.return args
    in
    produce p s args
end

module Make (G : GENV) (E : FreeOverride.S) =
  Make_with (PMap.BaseImplSat (PMap.LocationIndex)) (G) (E)
