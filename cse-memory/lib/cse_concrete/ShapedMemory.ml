(** The whole memory over a block ([ShapedStack.v], [Shaped_Stack]), concretely:
    each layer's step as the Rocq gives it under "The step as a function", over
    the layer below, and kept apart as there: the block ([ShapedTree]), the
    permission level ([Perm]), [free_mm] and its override ([Free]), the map and
    its pointer boundary ([Map]), the move and the store of zeros ([Move]), and
    the validity test above them ([Valid]). Arguments and outputs are lists of
    CSE values ([Val.t]), the errors' reasons included, as in the Rocq.

    [step] allocates at [fresh_key], the least key past every held one; a key is
    a location name, [$l<n>] for the [n]th allocation, the name Gillian-C's
    concrete memory gives its block [n]. A step the Rocq leaves undefined (a
    decode refused, the descent's fuel, the move's impossible rows) is
    unreachable on a well-formed state; here it raises [Undefined_step]. *)

(** What the memory reads of a block: the shaped tree's ([ShapedTree]). *)
module type BLOCK = sig
  type tree

  (** The tree, if any, and the bound, if one is held *)
  type t = tree option * Z.t option

  type action = Lookup | Mutate

  val pp : t Fmt.t
  val step : t -> action -> Val.t list -> (Val.coutcome * t * Val.t list) option
  val cmm_init : Val.t list -> t option
  val cmm_init_zeroed : Z.t -> t
  val zeros : Z.t -> tree
  val load_subtree_step : t -> Z.t -> Z.t -> (Val.coutcome * tree option) option
  val store_subtree_step : t -> Z.t -> tree -> Val.coutcome * t
  val tree_is_unit : tree -> bool
  val tree_covers : tree -> Z.t -> bool
  val free_gaps : t -> (Z.t * Z.t) list
  val holds_cell : tree -> Z.t -> bool
end

(** What the name of a block starts with. *)
let key_prefix = "$l"

module Make (ST : BLOCK) = struct
  exception Undefined_step of string

  let undefined name = raise (Undefined_step name)

  (** {1 The permission layer}

      [PermissionLayer.v]; [ShapedStack.v] [perm_step]. *)
  module Perm = struct
    (** [lvl_nonempty] .. [lvl_freeable] *)
    let lvl_nonempty = 0

    let lvl_readable = 1
    let lvl_writable = 2
    let lvl_freeable = 3

    (** [perm_action] *)
    type action = Tree of ST.action | Drop_perm

    (** [threshold] *)
    let threshold : ST.action -> int = function
      | Lookup -> lvl_readable
      | Mutate -> lvl_writable

    (** [perm_t]: the level, if held, beside the block *)
    type t = int option * ST.t

    (** [perm_init]: a fresh block at level 3 *)
    let perm_init (vs : Val.t list) : t option =
      Option.map (fun s -> (Some lvl_freeable, s)) (ST.cmm_init vs)

    (** [drop_args] *)
    let drop_args (vs : Val.t list) : (Val.t * Z.t) option =
      match vs with
      | [ v; VNat q ] -> Some (v, q)
      | _ -> None

    let lvl i : Val.t = VNat (Z.of_int i)

    (** [perm_step] *)
    let perm_step ((op, s) as mu : t) (a : action) (vs : Val.t list) :
        (Val.coutcome * t * Val.t list) option =
      match (a, op) with
      | Tree b, None ->
          Some (Cout_miss, mu, [ VString "perm: miss"; lvl (threshold b) ])
      | Tree b, Some p -> (
          if p < threshold b then
            Some (Cout_err, mu, [ VString "perm: too low" ])
          else
            match ST.step s b vs with
            | Some (co, s', vs') -> Some (co, (Some p, s'), vs')
            | None -> None)
      | Drop_perm, None ->
          Some (Cout_miss, mu, [ VString "perm: miss"; lvl lvl_freeable ])
      | Drop_perm, Some p -> (
          match drop_args vs with
          | Some (_, q) ->
              if Z.lt (Z.of_int lvl_freeable) q then
                Some (Cout_err, mu, [ VString "drop_perm: args" ])
              else if p < lvl_freeable then
                Some (Cout_err, mu, [ VString "perm: too low" ])
              else Some (Cout_ok, (Some (Z.to_int q), s), [])
          | None -> Some (Cout_err, mu, [ VString "drop_perm: args" ]))

    (** [CanonicalTree.v] [entry_outs]: a move entry's miss is the cells' *)
    let entry_outs : Val.coutcome -> Val.t list = function
      | Cout_miss -> [ VString "miss"; VString "cell" ]
      | Cout_ok | Cout_err -> []

    (** [perm_load_step] *)
    let perm_load_step ((op, s) : t) lo hi :
        (Val.coutcome * ST.tree option * Val.t list) option =
      match op with
      | None ->
          Some (Cout_miss, None, [ VString "perm: miss"; lvl lvl_readable ])
      | Some n -> (
          if n < lvl_readable then Some (Cout_err, None, [])
          else
            match ST.load_subtree_step s lo hi with
            | Some (co, p) -> Some (co, p, entry_outs co)
            | None -> None)

    (** [block_store_step]: [pasted] gives the tree that a move pastes at an
        offset in place of the one it loaded, and [paste_refused] the outputs of
        the error with which a paste is refused, before the block looks at its
        tree ([Block_Changes]) *)
    let block_store_step
        ?(pasted = fun _ w -> w)
        ?(paste_refused = fun _ _ -> None)
        s
        lo
        w : Val.coutcome * ST.t * Val.t list =
      match paste_refused lo w with
      | Some outs -> (Cout_err, s, outs)
      | None ->
          let co, s' = ST.store_subtree_step s lo (pasted lo w) in
          (co, s', entry_outs co)

    (** [perm_store_step] *)
    let perm_store_step ?pasted ?paste_refused ((op, s) as mu : t) lo w :
        Val.coutcome * t * Val.t list =
      match op with
      | None -> (Cout_miss, mu, [ VString "perm: miss"; lvl lvl_writable ])
      | Some n ->
          if n < lvl_writable then (Cout_err, mu, [])
          else
            let co, s', vs = block_store_step ?pasted ?paste_refused s lo w in
            (co, (Some n, s'), vs)
  end

  (** {1 [free_mm] and its override}

      [Freeable.v], [PermissionFree.v]; [ShapedStack.v] [free_step],
      [pfree_step]. *)
  module Free = struct
    (** [free_t]: a live block, a freed one, or [free_mm]'s unit *)
    type t = SL of Perm.t | SR | SZERO

    (** [action_free] *)
    type action = Sub of Perm.action | Free

    (** [perm_zero]: no level, no tree, no bound *)
    let perm_zero : Perm.t = (None, (None, None))

    (** [perm_empty]: no level, no bound, and no cell *)
    let perm_empty : Perm.t -> bool = function
      | None, (otr, None) -> (
          match otr with
          | None -> true
          | Some tr -> ST.tree_is_unit tr)
      | _ -> false

    (** [covered]: [free]'s test, read off the tree *)
    let covered : Perm.t -> bool = function
      | Some _, (Some tr, Some bnd) -> ST.tree_covers tr bnd
      | Some _, (None, Some bnd) -> Z.equal bnd Z.zero
      | _ -> false

    (** [FreeOverride.v] [miss_outs], of what [PermissionFree.v] says is lacking
    *)
    let miss_outs perm bound (gs : (Z.t * Z.t) list) : Val.t list =
      let open Val in
      (VString "free err: miss" :: (if perm then [] else [ VString "perm" ]))
      @ (if bound then [] else [ VString "bounds" ])
      @ List.concat_map
          (fun (lo, hi) -> [ VString "cells"; VNat lo; VNat hi ])
          gs

    (** [miss_report] *)
    let miss_report op (s : ST.t) : Val.t list =
      miss_outs (Option.is_some op) (Option.is_some (snd s)) (ST.free_gaps s)

    (** [Freeable.v] [lift_outs] *)
    let lift_outs (co : Val.coutcome) outs : Val.t list =
      match co with
      | Cout_ok -> outs
      | Cout_err -> VString "free sub: err" :: outs
      | Cout_miss -> VString "free sub: miss" :: outs

    (** [free_wrap]: a result holding nothing is the unit *)
    let free_wrap mu = if perm_empty mu then SZERO else SL mu

    (** [free_step] *)
    let free_step (mu : t) (a : action) (vs : Val.t list) :
        (Val.coutcome * t * Val.t list) option =
      match a with
      | Sub b -> (
          match mu with
          | SL mu0 -> (
              match Perm.perm_step mu0 b vs with
              | Some (co, mu', vs') -> Some (co, free_wrap mu', lift_outs co vs')
              | None -> None)
          | SR -> (
              match Perm.perm_step perm_zero b vs with
              | Some (Cout_err, _, vs') ->
                  Some (Cout_err, SR, lift_outs Cout_err vs')
              | Some (Cout_miss, _, _) ->
                  Some (Cout_err, SR, [ VString "free sub: use after free" ])
              | _ -> None)
          | SZERO -> (
              match Perm.perm_step perm_zero b vs with
              | Some (co, mu', vs') -> Some (co, free_wrap mu', lift_outs co vs')
              | None -> None))
      | Free -> (
          match vs with
          | _ :: _ -> Some (Cout_err, mu, [ VString "free err: args length" ])
          | [] -> (
              match mu with
              | SL mu0 ->
                  if covered mu0 then Some (Cout_ok, SR, [])
                  else Some (Cout_miss, mu, [ VString "free err: miss" ])
              | SR -> Some (Cout_err, mu, [ VString "free err: double free" ])
              | SZERO -> Some (Cout_miss, SZERO, [ VString "free err: miss" ])))

    (** [pfree_step]: [free] on a live block errs below level 3, frees it when
        it is covered and misses when not; on an absent block it misses *)
    let pfree_step (mu : t) (a : action) (vs : Val.t list) :
        (Val.coutcome * t * Val.t list) option =
      match (a, vs, mu) with
      | Free, [], SL (Some n, s) ->
          if n < Perm.lvl_freeable then
            Some (Cout_err, mu, [ VString "free err: perm" ])
          else if covered (Some n, s) then Some (Cout_ok, SR, [])
          else Some (Cout_miss, mu, miss_report (Some n) s)
      | Free, [], SL (None, s) -> Some (Cout_miss, mu, miss_report None s)
      | Free, [], SZERO -> Some (Cout_miss, SZERO, miss_outs false false [])
      | _, _, _ -> free_step mu a vs

    (** [pfree_init] *)
    let pfree_init vs = Option.map (fun p -> SL p) (Perm.perm_init vs)

    (** [free_load_step] *)
    let free_load_step (v : t) lo hi :
        (Val.coutcome * ST.tree option * Val.t list) option =
      match v with
      | SL mu -> Perm.perm_load_step mu lo hi
      | SR -> Some (Cout_err, None, [])
      | SZERO -> Some (Cout_miss, None, [ VString "miss"; VString "block" ])

    (** [free_store_step] *)
    let free_store_step ?pasted ?paste_refused (v : t) lo w :
        Val.coutcome * t * Val.t list =
      match v with
      | SL mu ->
          let co, mu', vs =
            Perm.perm_store_step ?pasted ?paste_refused mu lo w
          in
          (co, SL mu', vs)
      | SR -> (Cout_err, v, [])
      | SZERO -> (Cout_miss, SZERO, [ VString "miss"; VString "block" ])
  end

  (** {1 The map and its pointer boundary}

      [Map.v], [AllocMap.v], [PointerAllocMap.v]; [ShapedStack.v] [map_step_at],
      [addr_step_at]. *)
  module Map = struct
    module SMap = Stdlib.Map.Make (String)

    (** The map, with the index of its fresh key: [next] is one past the largest
        [n] of a held key [$l<n>], so [fresh_key] reads it rather than the whole
        domain. *)
    type t = { blocks : Free.t SMap.t; next : int }

    let empty = { blocks = SMap.empty; next = 1 }

    let key_index k =
      let lp = String.length key_prefix in
      if String.length k > lp && String.equal (String.sub k 0 lp) key_prefix
      then int_of_string_opt (String.sub k lp (String.length k - lp))
      else None

    let insert k v mu =
      {
        blocks = SMap.add k v mu.blocks;
        next =
          (match key_index k with
          | Some i when i >= mu.next -> i + 1
          | _ -> mu.next);
      }

    (** [fresh_key]: the least key past every held one *)
    let fresh_key mu = key_prefix ^ string_of_int mu.next

    (** [get_entry]: an absent block reads as the unit *)
    let get_entry a mu =
      match SMap.find_opt a mu.blocks with
      | Some v -> v
      | None -> Free.SZERO

    (** [set_entry]: writing the unit deletes the entry *)
    let set_entry a (v : Free.t) mu =
      match v with
      | SZERO -> { mu with blocks = SMap.remove a mu.blocks }
      | _ -> insert a v mu

    (** [map_cmm]'s actions *)
    type action = Sub' of Free.action | New

    (** [Map.v] [lift_outs] *)
    let lift_outs addr (co : Val.coutcome) outs : Val.t list =
      match co with
      | Cout_ok -> outs
      | Cout_err -> VString "map-lookup err: sub" :: addr :: outs
      | Cout_miss -> VString "map-lookup miss: sub" :: addr :: outs

    (** [map_step_at] *)
    let map_step_at k mu (a : action) (vs : Val.t list) :
        (Val.coutcome * t * Val.t list) option =
      match a with
      | Sub' b -> (
          match vs with
          | [] ->
              Some (Cout_err, mu, [ VString "map-lookup err: missing address" ])
          | v :: ins -> (
              match v with
              | VLoc a -> (
                  match Free.pfree_step (get_entry a mu) b ins with
                  | Some (co, e', outs) ->
                      Some (co, set_entry a e' mu, lift_outs (VLoc a) co outs)
                  | None -> None)
              | _ -> Some (Cout_err, mu, [ VString "map-lookup err: type"; v ]))
          )
      | New -> (
          match Free.pfree_init vs with
          | None -> Some (Cout_err, mu, [ VString "new err" ])
          | Some e -> Some (Cout_ok, insert k e mu, [ VLoc k ]))

    (** [PointerAllocMap.v] [ptrofs_z]: modulo [2^64] *)
    let modulus = Z.shift_left Z.one 64

    let ptrofs_z i = Z.erem i modulus

    (** [ptrofs_nat] *)
    let ptrofs_nat i = ptrofs_z i

    (** [norm_val]: a pointer keeps its block and has its offset wrapped *)
    let norm_val : Val.t -> Val.t = function
      | VPtr (b, o) -> VPtr (b, ptrofs_z o)
      | v -> v

    (** [size_tr] *)
    let size_tr (ins : Val.t list) : Val.t list =
      match ins with
      | [ VInt i ] -> [ VInt (ptrofs_z i) ]
      | _ -> ins

    (** [addr_tr]: a lone address is a whole-block operation and must be a base
        pointer; otherwise its offset becomes the block's [VNat] offset and
        every following value is normalised *)
    let addr_tr (ins : Val.t list) : (string * Val.t list) option =
      match ins with
      | [] -> None
      | v :: rest -> (
          match v with
          | VPtr (p, o) -> (
              match rest with
              | [] -> if Z.equal o Z.zero then Some (p, []) else None
              | _ :: _ ->
                  Some (p, Val.VNat (ptrofs_nat o) :: List.map norm_val rest))
          | _ -> None)

    (** [new_out]: an allocation answers the block's base pointer *)
    let new_out (_ : Val.t list) a : Val.t = VPtr (a, Z.zero)

    (** [AllocMap.v] [ins_tr] *)
    let ins_tr (a : action) ins : Val.t list option =
      match a with
      | New -> Some (size_tr ins)
      | Sub' _ -> (
          match addr_tr ins with
          | Some (k, sub) -> Some (Val.VLoc k :: sub)
          | None -> None)

    (** [AllocMap.v] [outs_tr] *)
    let outs_tr (a : action) ins (co : Val.coutcome) outs : Val.t list =
      match (a, co) with
      | New, Cout_ok -> (
          match outs with
          | [ Val.VLoc k ] -> [ new_out ins k ]
          | _ -> outs)
      | _, _ -> outs

    (** [AllocMap.v] [err_ins_outs] *)
    let err_ins_outs : Val.t list = [ VString "addr-map err: address" ]

    (** [addr_step_at] *)
    let addr_step_at k mu (a : action) vs :
        (Val.coutcome * t * Val.t list) option =
      match ins_tr a vs with
      | Some ins' -> (
          match map_step_at k mu a ins' with
          | Some (co, mu', outs) -> Some (co, mu', outs_tr a ins' co outs)
          | None -> None)
      | None -> Some (Cout_err, mu, err_ins_outs)

    (** A global's block, the port's ([CseMemory.exec_alloc_global]): at the
        location the compiler names it by, holding zeros, at level 3; its size
        crosses as an allocation's ([size_tr]). The location must not be held.
    *)
    let alloc_global k size mu : Val.coutcome * t * Val.t list =
      match SMap.find_opt k mu.blocks with
      | Some _ -> (Cout_err, mu, [ VString "allocglobal err: held"; VLoc k ])
      | None ->
          ( Cout_ok,
            set_entry k
              (SL (Some Perm.lvl_freeable, ST.cmm_init_zeroed (ptrofs_z size)))
              mu,
            [] )

    (** A function's block under [--allocated-functions], the port's
        ([CseMemory.function_block]): one undefined byte at level 0. *)
    let function_block k mu =
      match ST.cmm_init [ VInt Z.one ] with
      | Some s -> set_entry k (SL (Some Perm.lvl_nonempty, s)) mu
      | None -> undefined "Map.function_block"
  end

  (** {1 The move}

      [MoveAdder.v]; [ShapedStack.v] [move_step]. *)
  module Move = struct
    (** [move_addr] *)
    let move_addr : Val.t -> (string * Z.t) option = function
      | VPtr (p, o) -> Some (p, Map.ptrofs_nat o)
      | _ -> None

    (** [move_size]: C's [size_t] *)
    let move_size : Val.t -> Z.t option = function
      | VInt n -> Some (Map.ptrofs_nat n)
      | _ -> None

    (** [move_args]: [[dst; src; n]] *)
    let move_args (vs : Val.t list) =
      match vs with
      | [ vd; vsrc; vn ] -> (
          match (move_addr vd, move_addr vsrc, move_size vn) with
          | Some (kd, od), Some (ks, os), Some sz -> Some (kd, od, ks, os, sz)
          | _, _, _ -> None)
      | _ -> None

    (** [AddedStoreZeros.v] [place]: what a failure answers, the window of [n]
        bytes at [o] of the block [k] and the [words] of the block *)
    let place side k o n words : Val.t list =
      VString side :: VLoc k :: VNat o :: VNat n :: words

    (** The store of the window [w], a move's and the store of zeros' *)
    let store_window ?pasted ?paste_refused mu kd od sz w :
        Val.coutcome * Map.t * Val.t list =
      match
        Free.free_store_step ?pasted ?paste_refused (Map.get_entry kd mu) od w
      with
      | Cout_ok, e', _ -> (Cout_ok, Map.set_entry kd e' mu, [])
      | co, _, vt -> (co, mu, place "move: store" kd od sz vt)

    (** [move_step]: the source window is loaded, then stored into the
        destination, as [pasted] and [paste_refused] say
        ([Perm.block_store_step]); a size of zero succeeds before anything is
        looked up *)
    let move_step ?pasted ?paste_refused (mu : Map.t) (vs : Val.t list) :
        (Val.coutcome * Map.t * Val.t list) option =
      match move_args vs with
      | None -> Some (Cout_err, mu, [ VString "move err: args" ])
      | Some (kd, od, ks, os, sz) -> (
          if Z.equal sz Z.zero then Some (Cout_ok, mu, [])
          else
            match
              Free.free_load_step (Map.get_entry ks mu) os (Z.add os sz)
            with
            | Some (Cout_ok, Some w, _) ->
                Some (store_window ?pasted ?paste_refused mu kd od sz w)
            | Some (Cout_ok, None, _) -> None
            | Some (co, _, vl) -> Some (co, mu, place "move: load" ks os sz vl)
            | None -> None)

    (** [zeros_step]: of [[p; n]], [n] zero bytes from [p] on, as one store of
        one leaf. It is a move from [p] to itself whose load reads no byte, and
        a block that is not live fails in the load. *)
    let zeros_step (mu : Map.t) (vs : Val.t list) :
        Val.coutcome * Map.t * Val.t list =
      let args =
        match vs with
        | [ p; n ] -> move_args [ p; p; n ]
        | _ -> None
      in
      match args with
      | None -> (Cout_err, mu, [ VString "move err: args" ])
      | Some (k, o, _, _, n) -> (
          if Z.equal n Z.zero then (Cout_ok, mu, [])
          else
            let failed (co : Val.coutcome) words =
              (co, mu, place "move: load" k o n words)
            in
            match Map.get_entry k mu with
            | SZERO -> failed Cout_miss [ VString "miss"; VString "block" ]
            | SR -> failed Cout_err []
            | SL _ -> store_window mu k o n (ST.zeros n))
  end

  (** {1 The validity test}

      [ValidAdder.v]; [ShapedStack.v] [block_valid_step], [free_valid_step],
      [valid_step]: [valid_pointer] on a live block answers from its bound, or,
      without one, from its tree; on a freed block it answers [false]; it
      changes nothing. *)
  module Valid = struct
    (** [valid_at]: CompCert's [weak_valid_pointer] when [weak] *)
    let valid_at size o weak =
      if weak then Z.lt Z.zero size && Z.leq o size else Z.lt o size

    (** [tree_valid]: the block holds the byte at [o], or, weakly, the one
        before it ([o - 1] in [nat], so [0] at [0]) *)
    let tree_valid ((otr, _) : ST.t) o weak =
      let holds k =
        match otr with
        | Some tr -> ST.holds_cell tr k
        | None -> false
      in
      holds o || (weak && holds (if Z.equal o Z.zero then Z.zero else Z.pred o))

    (** [valid_args] *)
    let valid_args (vs : Val.t list) : (Z.t * bool) option =
      match vs with
      | [ VNat o; VBool w ] -> Some (o, w)
      | _ -> None

    (** [block_valid_step]: with the bound, its answer; without it, the tree's
    *)
    let block_valid_step (s : ST.t) (vs : Val.t list) :
        Val.coutcome * Val.t list =
      match (s, valid_args vs) with
      | (otr, None), Some (o, w) ->
          if tree_valid (otr, None) o w then (Cout_ok, [ VBool true ])
          else (Cout_miss, [ VString "valid: miss" ])
      | (_, None), None -> (Cout_miss, [ VString "valid: miss" ])
      | (_, Some size), Some (o, w) -> (Cout_ok, [ VBool (valid_at size o w) ])
      | (_, Some _), None -> (Cout_err, [ VString "valid_pointer: args" ])

    (** [free_valid_step] *)
    let free_valid_step (e : Free.t) (vs : Val.t list) :
        Val.coutcome * Val.t list =
      match e with
      | Free.SL (_, s) ->
          let co, outs = block_valid_step s vs in
          (co, Free.lift_outs co outs)
      | Free.SR -> (
          match valid_args vs with
          | Some _ -> (Cout_ok, [ VBool false ])
          | None -> (Cout_err, [ VString "valid_pointer: args" ]))
      | Free.SZERO ->
          (Cout_miss, [ VString "free sub: miss"; VString "valid: miss" ])

    (** [valid_step]: behind the map's pointer boundary *)
    let valid_step (mu : Map.t) (vs : Val.t list) : Val.coutcome * Val.t list =
      match Map.addr_tr vs with
      | None -> (Cout_err, Map.err_ins_outs)
      | Some (a, sub) ->
          let co, outs = free_valid_step (Map.get_entry a mu) sub in
          (co, Map.lift_outs (VLoc a) co outs)
  end

  (** {1 The whole memory's step} *)

  type t = Map.t

  (** The memory's actions ([VA.action_t], [with_store_zeros]): the map's,
      behind its boundary, the move, the store of zeros, and the validity test.
  *)
  type action = Base of Map.action | Move | Store_zeros | Valid

  (** [step_at] *)
  let step_at k (mu : t) (a : action) vs =
    match a with
    | Base a0 -> Map.addr_step_at k mu a0 vs
    | Move -> Move.move_step mu vs
    | Store_zeros -> Some (Move.zeros_step mu vs)
    | Valid ->
        let co, vs' = Valid.valid_step mu vs in
        Some (co, mu, vs')

  (** [step]: allocation at [fresh_key] *)
  let step (mu : t) (a : action) vs : Val.coutcome * t * Val.t list =
    match step_at (Map.fresh_key mu) mu a vs with
    | Some r -> r
    | None -> undefined "ShapedMemory.step"

  let initial : t = Map.empty

  (** The actions, as the stack spells them. *)
  let alloc = Base New

  let tree_act b = Base (Sub' (Sub (Tree b)))
  let load = tree_act Lookup
  let store = tree_act Mutate
  let free = Base (Sub' Free)
  let drop_perm = Base (Sub' (Sub Drop_perm))
  let valid_pointer = Valid
  let move = Move
  let store_zeros = Store_zeros

  let pp_entry fmt : Free.t -> unit = function
    | SL (op, s) ->
        Fmt.pf fmt "level %s, %a"
          (match op with
          | Some n -> string_of_int n
          | None -> "none")
          ST.pp s
    | SR -> Fmt.string fmt "freed"
    | SZERO -> Fmt.string fmt "empty"

  let pp fmt (mu : t) =
    Fmt.pf fmt "@[<v>%a@]"
      (Fmt.iter_bindings ~sep:Fmt.cut Map.SMap.iter (fun fmt (k, v) ->
           Fmt.pf fmt "@[<v 2>%s: %a@]" k pp_entry v))
      mu.blocks
end
