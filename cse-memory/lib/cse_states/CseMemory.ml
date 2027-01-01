(** The whole memory: blocks under Gillian's map, the actions added above the
    map, and the pointer boundary facing Gillian-C's runtime.

    - The map is Gillian's [OpenPMap] over locations, in the place of CSE's
      [map_mm] ([theories/Combinators/Map.v]): an absent location reads as an
      absent entry, and an entry that becomes empty is dropped. It finds a block
      by its location's name ([PMap.ALocImpl]), as Gillian-C's heap does, and
      asks the solver nothing: a block held under another name is not found, and
      an alias between two locations is not explored. CSE's map takes the key
      the path implies ([SE_sub_impl]); here a location is resolved against the
      path before the map is reached ([resolve_location]).
    - Allocation is an added action rather than the map's own: CSE's allocation
      branches on whether the size is zero ([BlockTree.v] [sinit_rel]), which
      the map's [instantiate] cannot do. It takes a fresh abstract location; CSE
      allocates at any key the map does not hold ([ShapedStack.v] [SME_new]).
    - The move is CSE's ([MoveAdder.v], [ShapedStack.v] [move_step]): a size of
      zero succeeds before anything is looked up; otherwise the source window is
      loaded (at least [Readable]) and stored into the destination (at least
      [Writable]), and only the destination is written back.
    - The store of zeros is CSE's ([AddedStoreZeros.v]): a move whose window is
      zeros in the place of what a source holds. A size of zero succeeds before
      anything is looked up.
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
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module Combinators = Gillian.Combinators
module PMap = Combinators.PMap
module Fix = Combinators.Fix
module Recovery_tactic = Gillian.General.Recovery_tactic

let modulus = Offset.modulus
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
    range. The solver is not asked where the path holds [e]'s two bounds as
    facts ([Offset.held_in_range]), as it does at most accesses. *)
let may_leave_range (e : Expr.t) : bool Delayed.t =
  let outside = Expr.Infix.(not (Expr.zero_i <= e && e < modulus_e)) in
  Delayed.of_resolver (fun ~curr_pc ->
      if Offset.held_in_range curr_pc.Monadic.Pc.pfs e then
        Delayed.resolve ~curr_pc (Delayed.return false)
      else
        try Delayed.resolve ~curr_pc (Delayed.check_sat outside)
        with Smt.SMT_unknown | Engine.Reduction.ReductionException _ ->
          Delayed.resolve ~curr_pc (Delayed.return true))

(** The sum that [e] is the wrap of ([Offset.unwrapped]), where the path holds
    the sum's two bounds as facts, so that the two are equal. The solver is not
    asked: a wrap whose sum nothing bounds is common in bi-abduction, and is met
    at every access through the pointer. *)
let held_sum (e : Expr.t) : Expr.t option Delayed.t =
  Delayed.of_resolver (fun ~curr_pc ->
      let held = Offset.held_in_range curr_pc.Monadic.Pc.pfs in
      let sum =
        match Offset.unwrapped e with
        | Some s when held s -> Some s
        | _ -> None
      in
      Delayed.resolve ~curr_pc (Delayed.return sum))

(** [ptrofs_z] ([PointerAllocMap.v]): the value modulo 2^64, in [\[0, 2^64)]. A
    symbolic value is wrapped only where the path admits a value outside that
    range; the wrap is written so that it is non-negative under a truncating
    modulus too. A value that is already the wrap of a sum [s] is taken as [s]
    where the path holds [s]'s bounds ([held_sum]): a pointer moved before its
    block's bound is known carries the wrap, and every fact about its cells
    would name it to the end of the path. With [--assume-no-wrap] in
    bi-abduction ([Cuts.no_wrap]), a value that can lie in the range is taken
    to, the range added to the path, and returned as it is. *)
let wrap (e : Expr.t) : Expr.t Delayed.t =
  let open Delayed.Syntax in
  match e with
  | Expr.Lit (Int z) -> Delayed.return (Expr.int_z (Z.erem z modulus))
  | _ ->
      let wrapped () =
        let* unwrapped = held_sum e in
        match unwrapped with
        | Some s -> Delayed.return s
        | None ->
            let+ may_leave = may_leave_range e in
            if may_leave then
              Expr.Infix.(
                Expr.imod (Expr.imod e modulus_e + modulus_e) modulus_e)
            else e
      in
      if Cuts.active Cuts.no_wrap then
        let inside = Expr.Infix.(Expr.zero_i <= e && e < modulus_e) in
        let* inside_sat = Delayed.check_sat inside in
        if inside_sat then Delayed.return ~learned:[ inside ] e else wrapped ()
      else wrapped ()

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

(** In bi-abduction ([act]), an action the model declines on vanishes. CSE's
    analysis derives nothing from an abort: it has no fix, and a step continues
    only on an outcome that is neither a miss nor an abort, or on a miss with a
    fix ([theories/Analysis/BiAbduction.v] [BIE_nomiss], [BIE_miss]). Gillian
    makes every failure without a fix a bug specification
    ([Abductor.process_sym_exec_result]), which would report a bug the model did
    not find. In every other mode an abort is reported as it is. *)
let vanish_aborts ~is_abort (r : ('a, 'e) result Delayed.t) :
    ('a, 'e) result Delayed.t =
  let open Delayed.Syntax in
  let* r = r in
  match r with
  | Error e
    when is_abort e
         && Gillian.Utils.Exec_mode.is_biabduction_exec
              !Gillian.Utils.Config.current_exec_mode -> Delayed.vanish ()
  | r -> Delayed.return r

(** {1 Locations}

    Gillian resolves a location through direct equalities alone
    ([Delayed.resolve_loc]). Where that fails, the map's index check and the
    value reader take a fresh location, which Gillian takes to differ from every
    other ([MyUtils.get_loc], [MonadicSVal.of_gil_expr]). A location that the
    path makes equal to a known one by other means would then be a second
    location, and the path false. So [resolve_location] tries three steps in
    turn, and leaves the fresh location for what none of them decides:
    - [Delayed.resolve_loc], which reads the path's top-level equalities.
    - The conjuncts of the path's formulas ([stated_location]). An equality of
      two pointer values, the list of [l] and an offset with the list of a
      location and an offset, is reduced to one formula, a conjunction, and its
      conjunct [l == location] is not a top-level equality. Reading it asks the
      solver nothing.
    - Entailment, against the locations the map holds and the path names. This
      finds a location that the path fixes only through other facts, such as two
      descriptions of one pointer related through list equalities.

    Each step uses an equality the path entails, so no state is added or
    dropped.

    Only the locations connected to the expression are asked about. The formulas
    of the path that share a logical variable or a location name with the
    expression, or with a formula already reached, are its part of the path; the
    rest shares no symbol with it. On a consistent path, a location that shares
    no symbol with that part is constrained only by the rest, which leaves the
    expression free, so the path cannot entail that the two are equal
    ([connected_symbols], [connected]). *)

(* The locations given and the ones the path condition names. *)
let known_locations keys (pc : Engine.Gpc.t) : Expr.t list =
  let add_locations acc f =
    let acc = SS.fold (fun a acc -> Expr.ALoc a :: acc) (Expr.alocs f) acc in
    SS.fold (fun l acc -> Expr.Lit (Loc l) :: acc) (Expr.clocs f) acc
  in
  let named = Engine.PFS.fold_left add_locations [] pc.Engine.Gpc.pfs in
  List.sort_uniq Expr.compare (keys () @ named)

(* A location the path states equal to [e]: the first conjunct of its
   formulas, each formula's [And] flattened, that is [e == l] or [l == e]
   with [l] an abstract location or a location literal. *)
let stated_location (pc : Engine.Gpc.t) (e : Expr.t) : Expr.t option =
  let rec conjuncts = function
    | Expr.BinOp (a, And, b) -> conjuncts a @ conjuncts b
    | f -> [ f ]
  in
  let location = function
    | (Expr.ALoc _ | Expr.Lit (Loc _)) as l -> Some l
    | _ -> None
  in
  let stated = function
    | Expr.BinOp (a, Equal, b) when Expr.equal a e -> location b
    | Expr.BinOp (a, Equal, b) when Expr.equal b e -> location a
    | _ -> None
  in
  Engine.PFS.fold_left
    (fun found f ->
      match found with
      | Some _ -> found
      | None -> List.find_map stated (conjuncts f))
    None pc.Engine.Gpc.pfs

(* A formula's symbols: its logical variables and the locations it names. *)
let symbols_of (f : Expr.t) : SS.t =
  SS.union (Expr.lvars f) (SS.union (Expr.alocs f) (Expr.clocs f))

(* The symbols of [e] and of the formulas of the path connected to it: those
   that share a symbol with [e] or with a formula already reached. *)
let connected_symbols (pc : Engine.Gpc.t) (e : Expr.t) : SS.t =
  let formulas =
    Engine.PFS.fold_left (fun acc f -> symbols_of f :: acc) [] pc.Engine.Gpc.pfs
  in
  let rec grow reached rest =
    match List.partition (fun f -> not (SS.disjoint f reached)) rest with
    | [], _ -> reached
    | joined, rest -> grow (List.fold_left SS.union reached joined) rest
  in
  grow (symbols_of e) formulas

(* A candidate the path may entail equal to the expression: one with no
   symbol, or one sharing a symbol with the expression's part of the path. *)
let connected (reached : SS.t) (k : Expr.t) : bool =
  let ks = symbols_of k in
  SS.is_empty ks || not (SS.disjoint ks reached)

(* [keys] gives the locations the map holds. *)
let resolve_location ~keys (e : Expr.t) : Expr.t Delayed.t =
  let open Delayed.Syntax in
  match e with
  | Expr.Lit _ | Expr.ALoc _ -> Delayed.return e
  | _ -> (
      let* resolved = Delayed.resolve_loc e in
      match resolved with
      | Some l -> Delayed.return (Expr.loc_from_loc_name l)
      | None -> (
          let* pc = Delayed.leak_pc_copy () in
          match stated_location pc e with
          | Some l -> Delayed.return l
          | None ->
              let candidates =
                List.filter
                  (connected (connected_symbols pc e))
                  (known_locations keys pc)
              in
              let rec first = function
                | [] -> Delayed.return e
                | k :: rest ->
                    if%ent Expr.Infix.(e == k) then Delayed.return k
                    else first rest
              in
              first candidates))

(* A pointer value's location, resolved as an index is. *)
let resolve_pointer ~keys (v : Expr.t) : Expr.t Delayed.t =
  let open Delayed.Syntax in
  match v with
  | Expr.EList [ l; o ] ->
      let+ l' = resolve_location ~keys l in
      if Expr.equal l l' then v else Expr.EList [ l'; o ]
  | _ -> Delayed.return v

(** What an allocation's arguments ask for. *)
type allocation =
  | Of_size of Expr.t
      (** a block of this size, on which [Sigs.STACK_BLOCK.alloc] branches *)
  | Instantiate of Expr.t list
      (** the block the entry makes of these arguments, without a branch *)

(** What the memory decides above its entries: what is done with a program's
    offsets, pointers and locations before they reach the map, and how a failure
    there is answered. [keys] gives the locations the map holds. *)
module type BOUNDARY = sig
  (** An offset or a size *)
  val wrap : Expr.t -> Expr.t Delayed.t

  (** A value a store writes *)
  val norm_val : Expr.t -> Expr.t Delayed.t

  (** The index an expression stands for, or the expression itself *)
  val resolve_location :
    keys:(unit -> Expr.t list) -> Expr.t -> Expr.t Delayed.t

  (** A value stored or produced, its location resolved *)
  val resolve_pointer : keys:(unit -> Expr.t list) -> Expr.t -> Expr.t Delayed.t

  (** [None] where the arguments are ill-shaped *)
  val allocation : Expr.t list -> allocation option

  (** Whether a move first finds that both its blocks are there and live, the
      destination first. Where it does not, each block is looked up when its
      window is, the source first. *)
  val move_finds_both : bool

  (** The arguments that make the entry's [dropperm] leave a block of one byte
      at the permission of a function's block, [Nonempty] *)
  val nonempty_args : Expr.t list

  (** Whether, in bi-abduction, an action the model declines on ends its path
      without a specification ([vanish_aborts]) *)
  val aborts_vanish : bool

  (** What a fix states of the offset of a pointer it introduces *)
  val offset_facts : Expr.t -> Expr.t list
end

(** CSE's boundary ([PointerAllocMap.v], [Pointer_Address]). *)
module Cse_boundary : BOUNDARY = struct
  let wrap = wrap
  let norm_val = norm_val
  let resolve_location = resolve_location
  let resolve_pointer = resolve_pointer

  let allocation = function
    | [ low; high ] when Expr.is_concrete_zero_i low -> Some (Of_size high)
    | [ size ] -> Some (Of_size size)
    | _ -> None

  let move_finds_both = false
  let nonempty_args = [ Expr.int PermLayer.lvl_nonempty ]
  let aborts_vanish = true
  let offset_facts o = [ Expr.Infix.(Expr.zero_i <= o && o < modulus_e) ]
end

module Make_with
    (I_Cons : functor
      (S : Combinators.MyMonadicSMemory.S)
      -> PMap.PMapImpl with module Entry = S)
    (B : BOUNDARY)
    (G : GENV)
    (E : FreeOverride.S) =
struct
  open B

  let vanish_aborts ~is_abort r =
    if aborts_vanish then vanish_aborts ~is_abort r else r

  (* The entry as the map holds it: an action's abort vanishes in
     bi-abduction ([vanish_aborts]). *)
  module Map_entry = struct
    include E

    let execute_action a s args =
      vanish_aborts
        ~is_abort:(fun e -> E.classify e = Sigs.Abort)
        (E.execute_action a s args)
  end

  module Map = PMap.MakeOpen (I_Cons) (Map_entry)

  (* The map's representation, for walking its entries; [Map.t] is
     [I_Cons (Map_entry).t]. *)
  module Entries = I_Cons (Map_entry)

  module Addition = struct
    type t = Map.t

    type action =
      | Alloc
      | Alloc_global
      | Move
      | Store_zeros
      | No_level_drop_perm

    type err_t =
      | Map_err of Map.err_t
      | Alloc_args of Expr.t list
          (** an abort: a block spans [\[0, size)], so an allocation's low end
              is 0 *)
      | Alloc_global_held of Expr.t
          (** an abort: the location a global is allocated at is held *)
      | No_level of string
          (** an abort: [dropperm] where the entry has none
              ([FreeOverride.no_level]) *)
      | Move_args of Expr.t list
          (** an error ([ME_err_args]), the store of zeros' too *)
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
        }
          (** the destination window failed ([ME_store]), or the store of zeros'
              only one *)
      | Block_action of Map.err_t
          (** a block action's failure, as the map answers it; carried in
              [With_index] *)
      | With_index of { index : Expr.t; err : err_t }
          (** [err], with the index the failed action handed the map: a block
              action's first argument, or the block of the move's window that
              failed. The index is for a fix's facts ([fix_facts]); in every
              other respect this is [err], and it is printed as [err] is
              ([plain]). *)
    [@@deriving show, yojson]

    let rec is_abort = function
      | Alloc_args _ | Alloc_global_held _ | No_level _ -> true
      | Move_load { err; _ } | Move_store { err; _ } ->
          E.classify err = Sigs.Abort
      | With_index { err; _ } -> is_abort err
      | Map_err _ | Block_action _ | Move_args _ -> false

    let list_actions () =
      [
        (Alloc, [ "low"; "high" ], [ "loc" ]);
        (Alloc_global, [ "loc"; "size" ], []);
        (Move, [ "dst_loc"; "dst_ofs"; "src_loc"; "src_ofs"; "size" ], []);
        (Store_zeros, [ "loc"; "ofs"; "size" ], []);
      ]

    (* [dropperm] is the front end's, named whatever the entry; the map's own
       is looked up first ([ActionAdder]), so this one is reached only where
       the entry has none, and refuses. It is not listed: it is no action of
       the stack's. *)
    let action_from_str = function
      | "alloc" -> Some Alloc
      | "allocglobal" -> Some Alloc_global
      | "move" -> Some Move
      | "store_zeros" -> Some Store_zeros
      | "dropperm" -> Some No_level_drop_perm
      | _ -> None

    let action_to_str = function
      | Alloc -> "alloc"
      | Alloc_global -> "allocglobal"
      | Move -> "move"
      | Store_zeros -> "store_zeros"
      | No_level_drop_perm -> "dropperm"

    let map_get s loc = DR.map_error (Map.get s loc) (fun e -> Map_err e)

    (* [ShapedStack.v] [map_step_at]'s [act_new] at a fresh location *)
    let alloc_fresh s entry =
      let open Delayed.Syntax in
      let* idx = PMap.LocationIndex.make_fresh () in
      DR.ok (Map.set ~idx ~idx':idx entry s, [ idx ])

    let exec_alloc s args =
      let open Delayed.Syntax in
      match allocation args with
      | Some (Of_size size) ->
          let* size = wrap size in
          let* entry = E.alloc ~size in
          alloc_fresh s entry
      | Some (Instantiate args) -> alloc_fresh s (fst (E.instantiate args))
      | None -> DR.error (Alloc_args args)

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

    (* The store of a window at [ofs] of the block at [loc], a move's and the
       store of zeros' *)
    let store_window s (loc, ofs) size window =
      let open DR.Syntax in
      let** s, loc', blk = map_get s loc in
      let** blk' =
        DR.map_error (E.store_subtree blk ~lo:ofs window) (fun err ->
            With_index
              { index = loc; err = Move_store { loc = loc'; ofs; size; err } })
      in
      DR.ok (Map.set ~idx:loc ~idx':loc' blk' s, [])

    (* A move between two blocks of which one is absent or freed fails as that
       block's window does; an absent block is found before a freed one. *)
    let find_both s (dst_loc, dst_ofs) (src_loc, src_ofs) size =
      let open DR.Syntax in
      let** s, dst_loc', dst = map_get s dst_loc in
      let** _, src_loc', src = map_get s src_loc in
      let store err = Move_store { loc = dst_loc'; ofs = dst_ofs; size; err } in
      let load err = Move_load { loc = src_loc'; ofs = src_ofs; size; err } in
      let blocks =
        [ (dst, dst_loc, dst_ofs, store); (src, src_loc, src_ofs, load) ]
      in
      let first holds = List.find_opt (fun (e, _, _, _) -> holds e) blocks in
      let failing =
        match first E.is_empty with
        | Some b -> Some b
        | None -> first E.is_empty_or_freed
      in
      match failing with
      | None -> DR.ok ()
      | Some (entry, index, ofs, failure) ->
          DR.map_error
            (DR.map
               (E.load_subtree entry ~lo:ofs ~hi:Expr.Infix.(ofs + size))
               ignore)
            (fun err -> With_index { index; err = failure err })

    (* [ShapedStack.v] [move_step]: [mark] is what the block keeps with the
       window *)
    let move_window s ~mark (dst_loc, dst_ofs) (src_loc, src_ofs) size =
      let open Delayed.Syntax in
      let open DR.Syntax in
      let* size = wrap size in
      let* dst_ofs = wrap dst_ofs in
      let* src_ofs = wrap src_ofs in
      let move_windows () =
        let** s, src_loc', src = map_get s src_loc in
        let** window =
          DR.map_error
            (E.load_subtree src ~lo:src_ofs ~hi:Expr.Infix.(src_ofs + size))
            (fun err ->
              With_index
                {
                  index = src_loc;
                  err = Move_load { loc = src_loc'; ofs = src_ofs; size; err };
                })
        in
        store_window s (dst_loc, dst_ofs) size (mark window)
      in
      if%sat Expr.Infix.(size == Expr.zero_i) then DR.ok (s, [])
      else if move_finds_both then
        let** () = find_both s (dst_loc, dst_ofs) (src_loc, src_ofs) size in
        move_windows ()
      else move_windows ()

    (* The destination, the source and the size, and a sixth argument where the
       block takes a value from the move's caller. *)
    let exec_move s args =
      match args with
      | [ dst_loc; dst_ofs; src_loc; src_ofs; size ] ->
          move_window s ~mark:Fun.id (dst_loc, dst_ofs) (src_loc, src_ofs) size
      | [ dst_loc; dst_ofs; src_loc; src_ofs; size; value ] -> (
          match E.mark_subtree value with
          | Some mark ->
              move_window s ~mark (dst_loc, dst_ofs) (src_loc, src_ofs) size
          | None -> DR.error (Move_args args))
      | _ -> DR.error (Move_args args)

    (* [AddedStoreZeros.v] [store_zeros_rule]. A block that is absent or freed
       fails here in the store, and in the Rocq in the move's load. *)
    let exec_store_zeros s args =
      let open Delayed.Syntax in
      match args with
      | [ loc; ofs; size ] ->
          let* size = wrap size in
          let* ofs = wrap ofs in
          if%sat Expr.Infix.(size == Expr.zero_i) then DR.ok (s, [])
          else
            let* zeros = E.zeros_subtree ~size in
            store_window s (loc, ofs) size zeros
      | _ -> DR.error (Move_args args)

    let[@inline] execute_action a s args =
      vanish_aborts ~is_abort
        (match a with
        | Alloc -> exec_alloc s args
        | Alloc_global -> exec_alloc_global s args
        | Move -> exec_move s args
        | Store_zeros -> exec_store_zeros s args
        | No_level_drop_perm ->
            DR.error (No_level (FreeOverride.no_level "dropperm")))

    let rec can_fix = function
      | Map_err e | Block_action e -> Map.can_fix e
      | Move_load { err; _ } | Move_store { err; _ } -> E.can_fix err
      | With_index { err; _ } -> can_fix err
      | Alloc_args _ | Alloc_global_held _ | Move_args _ | No_level _ -> false

    let lift_fixes loc =
      Fix.map_corepred (fun (p, ins, outs) ->
          (E.pred_to_str p, loc :: ins, outs))

    let rec get_fixes = function
      | Map_err e | Block_action e ->
          Fix.map_corepred
            (fun (p, ins, outs) -> (Map.pred_to_str p, ins, outs))
            (Map.get_fixes e)
      | Move_load { loc; ofs; size; err } | Move_store { loc; ofs; size; err }
        ->
          lift_fixes loc
            (E.window_fixes err ~lo:ofs ~hi:Expr.Infix.(ofs + size))
      | With_index { err; _ } -> get_fixes err
      | Alloc_args _ | Alloc_global_held _ | Move_args _ | No_level _ -> []

    let rec get_recovery_tactic s = function
      | Map_err e | Block_action e -> Map.get_recovery_tactic s e
      | Move_load { loc; _ } | Move_store { loc; _ } ->
          Recovery_tactic.try_unfold [ loc ]
      | With_index { err; _ } -> get_recovery_tactic s err
      | Alloc_args _ | Alloc_global_held _ | Move_args _ | No_level _ ->
          Recovery_tactic.none
  end

  include Combinators.ActionAdder.Make (Addition) (Map)

  (** A failure as the map and the move answer it, without the index
      [Addition.With_index] carries: what is printed and serialised. *)
  let rec plain = function
    | AddedErr (Addition.With_index { err; _ }) -> plain (AddedErr err)
    | AddedErr (Addition.Block_action e) -> BaseErr e
    | e -> e

  let pp_err_t fmt e = pp_err_t fmt (plain e)
  let show_err_t e = show_err_t (plain e)
  let err_t_to_yojson e = err_t_to_yojson (plain e)

  (** The facts a fix of [err] carries beside its resources ([get_fixes]).
      - Where the index the failed action handed the map is not the location the
        fix's resources name, the two are equal ([BiAbductionFixes.v]
        [block_ptr]: [k(base e) = k(e)]). The map takes a fresh location for an
        index the path does not resolve, and the path learns that the two are
        equal; the anti-frame, from which the precondition is made, receives
        only the fix ([BiState.execute_action]). Without the fact, the
        precondition would name a location nothing ties to the index, and could
        not be matched.
      - For CSE, a pointer the fix introduces has its offset in [\[0, 2^64)], as
        every pointer value crossing the boundary has ([ptrofs_z]); in general,
        what [B.offset_facts] states of it. *)
  let fix_facts (err : err_t) (fix : 'p Fix.t) : Expr.t list =
    let location =
      let loc =
        List.find_map
          (function
            | Fix.CorePred (_, loc :: _, _) -> Some loc
            | Fix.CorePred (_, [], _) | Fix.Types _ -> None)
          fix
      in
      match (err, loc) with
      | AddedErr (Addition.With_index { index; _ }), Some loc
        when not (Expr.equal index loc) -> [ Expr.Infix.(index == loc) ]
      | _ -> []
    in
    let objects =
      List.concat_map
        (function
          | Fix.Types tys ->
              List.filter_map
                (function
                  | e, Type.ObjectType -> Some e
                  | _ -> None)
                tys
          | Fix.CorePred _ -> [])
        fix
    in
    let offset_fact = function
      | Expr.EList [ l; o ] when List.exists (Expr.equal l) objects ->
          offset_facts o
      | _ -> []
    in
    location
    @ List.concat_map
        (function
          | Fix.CorePred (_, _, outs) -> List.concat_map offset_fact outs
          | Fix.Types _ -> [])
        fix

  (** The fixes of [err], each with its facts ([fix_facts]). A fix ([Fix.t]) has
      no atom for a fact, so a fact travels as the typing of the formula at
      [BooleanType], which the instance's memory turns back into the fact
      ([MonadicSMemory.get_fixes]). The block tree states the range of a fresh
      integer the same way ([BlockTree.get_fixes]); no other typing of a fix is
      at [BooleanType]. *)
  let get_fixes err =
    List.map
      (fun fix ->
        match fix_facts err fix with
        | [] -> fix
        | facts ->
            fix
            @ [ Fix.Types (List.map (fun f -> (f, Type.BooleanType)) facts) ])
      (get_fixes err)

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

  (* A function's block: one undefined byte, allocated, then dropped to level 0
     by the entry's [dropperm]. Neither branches, since the size and the levels
     are literals. Where the entry has no [dropperm], the refusal raises, as
     building the initial memory has no branch to end. *)
  let function_block () =
    let open Delayed.Syntax in
    let drop =
      match E.action_from_str "dropperm" with
      | Some a -> a
      | None -> failwith (FreeOverride.no_level "dropperm")
    in
    let branches =
      Delayed.resolve ~curr_pc:(Pc.init ())
        (let* entry = E.alloc ~size:Expr.one_i in
         E.execute_action drop entry nonempty_args)
    in
    match branches with
    | [ b ] -> (
        match Branch.value b with
        | Ok (entry, []) -> entry
        | Ok _ | Error _ ->
            failwith "CseMemory: a function's block did not drop")
    | _ -> failwith "CseMemory: a function's block did not allocate"

  let empty () =
    let m = Map.empty () in
    if not !CGEnv.allocated_functions then m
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

  let keys s () = Entries.fold (fun k _ acc -> k :: acc) s []
  let resolve_location s = resolve_location ~keys:(keys s)
  let resolve_pointer s = resolve_pointer ~keys:(keys s)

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
     pointer's location, the move's two blocks, and the block of a store of
     zeros. *)
  let resolve_action_args s a args =
    let open Delayed.Syntax in
    match (a, args) with
    | BaseAct _, loc :: chunk :: ofs :: v :: rest
      when String.equal (action_to_str a) "store" ->
        let* loc = resolve_location s loc in
        let+ v = resolve_pointer s v in
        loc :: chunk :: ofs :: v :: rest
    | BaseAct _, _ -> resolve_index s args
    | AddedAct Addition.Move, dst :: dst_ofs :: src :: rest ->
        let* dst = resolve_location s dst in
        let+ src = resolve_location s src in
        dst :: dst_ofs :: src :: rest
    | AddedAct Addition.Store_zeros, _ -> resolve_index s args
    | AddedAct _, _ -> Delayed.return args

  (* A block action's failure keeps the index the action handed the map, for
     the fix's facts. *)
  let[@inline] execute_action a s args =
    let open Delayed.Syntax in
    let* args = adapt_args (action_to_str a) args in
    let* args = resolve_action_args s a args in
    let+ r = execute_action a s args in
    match (a, r, args) with
    | BaseAct _, Ok (s', _ :: rest), _ -> Ok (s', rest)
    | BaseAct _, Error (BaseErr err), index :: _ ->
        Error
          (AddedErr
             (Addition.With_index { index; err = Addition.Block_action err }))
    | _, r, _ -> r

  (* A window resource's start crosses the boundary as an access offset does
     ([AllocMap.v] [SPR_addr], [SCR_addr]). *)
  let adapt_pred_args name args =
    let open Delayed.Syntax in
    match (name, args) with
    | ("single" | "array" | "part" | "hole" | "zeros"), loc :: ofs :: rest ->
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
      | "part", [ loc; ofs; chunk; from; upto; v ] ->
          let+ v = resolve_pointer s v in
          [ loc; ofs; chunk; from; upto; v ]
      | _ -> Delayed.return args
    in
    produce p s args
end

module Make (G : GENV) (E : FreeOverride.S) =
  Make_with (PMap.ALocImpl) (Cse_boundary) (G) (E)
