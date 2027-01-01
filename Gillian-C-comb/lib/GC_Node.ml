(** Gillian-C's tree node ([Gillian-C/lib/SHeapTree.ml], [Node]) as a node of
    the block tree ([Sigs.NODE]).

    A node holds its content and its permission. Values and arrays are
    Gillian-C's ([Cgil_lib.MonadicSVal]), called as they are. [Node] is private
    to [SHeapTree], so its rules are written out here; each names the lines it
    follows. Two rules of Gillian-C that look like slips are kept, since the
    instance answers as Gillian-C does: the guard of a load from an array at a
    chunk of another width ([decode]), and the order of the two widths where
    zeros meet an array ([merge]). *)

open Gil_syntax
open Monadic
open Cse_memory.Cse_states
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime
module DR = Delayed_result
module DO = Delayed_option
module SS = Gillian.Utils.Containers.SS
module Chunk = Cgil_lib.Chunk
module Perm = Cgil_lib.Perm
module NSVal = Cgil_lib.SVal
module SVal = Cgil_lib.MonadicSVal
module SVArr = SVal.SVArray
module ValueTranslation = Cgil_lib.ValueTranslation

(** {1 Chunks}

    The tree's interface names chunks by the port's type, which has one chunk
    more, a capability's. *)

module Port_chunk = Cse_memory.Chunk

let to_port : Chunk.t -> Port_chunk.t = function
  | Mint8signed -> Mint8signed
  | Mint8unsigned -> Mint8unsigned
  | Mint16signed -> Mint16signed
  | Mint16unsigned -> Mint16unsigned
  | Mint32 -> Mint32
  | Mint64 -> Mint64
  | Mfloat32 -> Mfloat32
  | Mfloat64 -> Mfloat64
  | Mptr -> Mptr

let of_port : Port_chunk.t -> Chunk.t = function
  | Mint8signed -> Mint8signed
  | Mint8unsigned -> Mint8unsigned
  | Mint16signed -> Mint16signed
  | Mint16unsigned -> Mint16unsigned
  | Mint32 -> Mint32
  | Mint64 -> Mint64
  | Mfloat32 -> Mfloat32
  | Mfloat64 -> Mfloat64
  | Mptr -> Mptr
  | Mcap _ -> failwith "GC_Node: Gillian-C has no capability chunk"

let chunk_of_string s = Some (to_port (ValueTranslation.chunk_of_string s))

(** {1 The node} *)

type qty = Totally | Partially [@@deriving yojson]

(* 116-121 *)
type mem_val =
  | Zeros
  | Undef of qty
  | Single of { chunk : Chunk.t; value : SVal.t }
  | Array of { chunk : Chunk.t; values : SVArr.t }
[@@deriving yojson]

(** [min_perm] is the least permission of a byte of the node, [exact_perm] the
    permission of all of them where they have one (136-143). What [SHeapTree]
    calls [NotOwned] is the tree's ([BlockTree.tnode]). *)
type t = { min_perm : Perm.t; exact_perm : Perm.t option; mem_val : mem_val }
[@@deriving yojson]

(* 146-147 *)
let make_owned ~mem_val ~perm =
  { mem_val; min_perm = perm; exact_perm = Some perm }

(* 174-188 *)
let pp fmt { exact_perm; mem_val; _ } =
  let perm = Fmt.Dump.option Perm.pp in
  match mem_val with
  | Zeros -> Fmt.pf fmt "ZEROS (%a)" perm exact_perm
  | Undef Totally -> Fmt.pf fmt "TOTALLY UNDEF (%a)" perm exact_perm
  | Undef Partially -> Fmt.pf fmt "PARTIALLY UNDEF (%a)" perm exact_perm
  | Single { chunk; value } ->
      Fmt.pf fmt "(%a : %a) (%a)" SVal.pp value Chunk.pp chunk perm exact_perm
  | Array { chunk; values } ->
      Fmt.pf fmt "(%a : many %a) (%a)" SVArr.pp values Chunk.pp chunk perm
        exact_perm

(* No access is tested for alignment (1412-1413, 1431). *)
let aligned _ _ = Expr.true_

(* 647, 1220-1222 *)
let init ~size:_ = make_owned ~perm:Perm.Freeable ~mem_val:(Undef Totally)

(* 617-623 *)
let folds = function
  | { exact_perm = Some _; mem_val = Zeros | Undef Totally; _ } -> true
  | _ -> false

(* 219-256. A cut through one value leaves two undefined halves; an array is cut
   at the quotient of the widths, whatever the cut. *)
let split { min_perm; exact_perm; mem_val } ~lo ~hi ~at =
  let open Delayed.Syntax in
  let mk mem_val = { min_perm; exact_perm; mem_val } in
  match mem_val with
  | Zeros -> DR.ok (mk Zeros, mk Zeros)
  | Undef Totally | Single _ -> DR.ok (mk (Undef Totally), mk (Undef Totally))
  | Array { chunk; values } ->
      let mk_arr values =
        let+ value = SVArr.to_single_value ~chunk values in
        match value with
        | Some value -> mk (Single { chunk; value })
        | None -> mk (Array { chunk; values })
      in
      let len_left, len_right =
        let open Expr.Infix in
        let sz = Expr.int (Chunk.size chunk) in
        ((at - lo) / sz, (hi - at) / sz)
      in
      let* left = mk_arr (SVArr.array_sub values (Expr.int 0) len_left) in
      let+ right = mk_arr (SVArr.array_sub values len_left len_right) in
      Ok (left, right)
  | Undef Partially -> failwith "Should never split a partially undef node"

(* 258-319 *)
let merge ~left:a ~lo ~mid ~right:b ~hi =
  let open SVal.Infix in
  let ret = Delayed.return in
  let min_perm = Perm.min a.min_perm b.min_perm in
  let exact_perm =
    match (a.exact_perm, b.exact_perm) with
    | Some pa, Some pb when pa == pb -> Some pa
    | _, _ -> None
  in
  let mk mem_val = { min_perm; mem_val; exact_perm } in
  let sizes chunk =
    let open Expr.Infix in
    let size_chunk = Chunk.size_expr chunk in
    ((mid - lo) / size_chunk, (hi - mid) / size_chunk)
  in
  let array_or_undef chunk = function
    | Some values -> ret (mk (Array { chunk; values }))
    | None -> ret (mk (Undef Partially))
  in
  let concat chunk left right =
    Delayed.map (SVArr.concat_knowing_size left right) (fun values ->
        mk (Array { chunk; values }))
  in
  match (a.mem_val, b.mem_val) with
  | Zeros, Zeros -> ret (mk Zeros)
  | Undef Totally, Undef Totally -> ret (mk (Undef Totally))
  | Single { chunk = cl; value = vl }, Single { chunk = cr; value = vr }
    when Chunk.equal cl cr -> array_or_undef cl (vl ^: SVArr.singleton vr)
  | Single { chunk = cl; value = vl }, Array { chunk = cr; values = vr }
    when Chunk.equal cl cr -> array_or_undef cl (vl ^: vr)
  | Array { chunk = cl; values = vl }, Single { chunk = cr; value = vr }
    when Chunk.equal cl cr -> array_or_undef cl (vl @: SVArr.singleton vr)
  | Array { chunk = cl; values = vl }, Array { chunk = cr; values = vr }
    when Chunk.equal cl cr ->
      let size_l, size_r = sizes cl in
      concat cl (vl, size_l) (vr, size_r)
  | Array { chunk; values }, Zeros ->
      let size_l, size_r = sizes chunk in
      concat chunk (values, size_l) (AllZeros, size_r)
  | Zeros, Array { chunk; values } ->
      (* Each side is given the other's width, as at 317. *)
      let size_l, size_r = sizes chunk in
      concat chunk (AllZeros, size_r) (values, size_l)
  | _, _ -> ret (mk (Undef Partially))

(** {1 Reading} *)

(* 321-349 *)
let decode_bytes_to_unsigned_int ~chunk arr size =
  let open Delayed.Syntax in
  let* values = SVArr.reduce arr in
  match values with
  | AllZeros -> Delayed.return (SVal.zero_of_chunk chunk)
  | Arr e ->
      let two_pow_8 i = Int.shift_left 1 (8 * i) in
      let open Expr.Infix in
      if%sat Expr.list_length e == Expr.int size then
        let bytes = List.init size (fun i -> Expr.list_nth e i) in
        let _, v =
          List.fold_left
            (fun (i, acc) v -> (Int.pred i, (v * Expr.int (two_pow_8 i)) + acc))
            (Int.pred size, Expr.int 0)
            bytes
        in
        let learned =
          List.filter_map
            (function
              | Expr.Lit Undefined -> None
              | byte -> Some (byte >= Expr.int 0 && byte <= Expr.int 255))
            bytes
        in
        let* v = SVal.of_chunk_and_expr chunk v in
        Delayed.return ~learned v
      else Delayed.return SVal.SUndefined
  | AllUndef -> Delayed.return SVal.SUndefined

(* How many bytes a load at this chunk reads from an array of unsigned bytes
   (370-386) *)
let bytes_of_wide_load (chunk : Chunk.t) =
  match chunk with
  | Mint16unsigned -> Some 2
  | Mint32 -> Some 4
  | Mint64 -> Some 8
  | Mptr -> Some (if Compcert.Archi.ptr64 then 8 else 4)
  | _ -> None

(* 351-419, the value only: the permission is the node's [exact_perm]. *)
let decode ~chunk mem_val : SVal.t Delayed.t =
  let open Delayed.Syntax in
  let ret = Delayed.return in
  match mem_val with
  | Zeros -> ret (SVal.zero_of_chunk chunk)
  | Undef _ -> ret SVal.SUndefined
  | Single { chunk = m_chunk; value } ->
      ret (if Chunk.phy_equal m_chunk chunk then value else SUndefined)
  | Array { chunk = Mint8unsigned; values }
    when Option.is_some (bytes_of_wide_load chunk) ->
      decode_bytes_to_unsigned_int ~chunk values
        (Option.get (bytes_of_wide_load chunk))
  | Array { chunk = chunk_b; values } when Chunk.equal chunk chunk_b -> (
      let* values = SVArr.reduce values in
      if not (Chunk.could_be_ptr chunk) then
        DO.value ~default:SVal.SUndefined (SVArr.to_single_value ~chunk values)
      else
        match values with
        | AllZeros -> ret (SVal.zero_of_chunk chunk)
        | Arr (EList [ a ]) -> (
            let obj = SVal.Patterns.obj in
            let integer = SVal.Patterns.integer in
            match%ent a with
            | integer ->
                ret
                  (if Compcert.Archi.ptr64 then SVal.SVlong a else SVal.SVint a)
            | obj -> (
                let* value = SVal.of_gil_expr a in
                match value with
                | Some value -> ret value
                | None -> failwith "Look here, something's wrong")
            | _ -> ret SVal.SUndefined)
        | _ -> ret SVal.SUndefined)
  | Array { chunk = c; values }
    when Chunk.size c < Chunk.size chunk == SVArr.sure_is_all_zeros values ->
      (* [<] binds tighter than [==], as at 416: also zero where the elements are
         no narrower than the load and not known to be all zeros. *)
      ret (SVal.zero_of_chunk chunk)
  | Array _ -> ret SVal.SUndefined

(* 421-486, the values only *)
let decode_arr ~size ~chunk mem_val : SVArr.t Delayed.t =
  let open Delayed.Syntax in
  let ret = Delayed.return in
  let split_array_in ~size ~amount arr =
    match arr with
    | SVArr.AllUndef -> List.init amount (fun _ -> SVArr.AllUndef)
    | AllZeros -> List.init amount (fun _ -> SVArr.AllZeros)
    | Arr e ->
        let i f = Expr.int f in
        List.init amount (fun k ->
            SVArr.Arr
              (Expr.list_sub ~lst:e ~start:(i (k * size)) ~size:(i size)))
  in
  let decode_several_unsigned_ints_of_bytes ~amount arr =
    let size = Chunk.size chunk in
    let rec get_values = function
      | [] -> Fmt.failwith "EMPTY ARRAY ??"
      | [ one_value ] ->
          let+ that_value =
            decode_bytes_to_unsigned_int ~chunk one_value size
          in
          SVArr.singleton that_value
      | a :: r ->
          let* that_value = decode_bytes_to_unsigned_int ~chunk a size in
          let+ rest = get_values r in
          Option.get @@ SVArr.array_cons that_value rest
    in
    get_values (split_array_in ~size ~amount arr)
  in
  match mem_val with
  | Zeros -> ret SVArr.AllZeros
  | Undef _ -> ret SVArr.AllUndef
  | Single { chunk = m_chunk; value } ->
      ret
        (if Chunk.equal m_chunk chunk then SVArr.singleton value
         else SVArr.AllUndef)
  | Array { chunk = Mint8unsigned; values }
    when Chunk.equal chunk Mint64
         || (Chunk.equal chunk Mptr && Compcert.Archi.ptr64) -> (
      match size with
      | Expr.Lit (Int amount) ->
          decode_several_unsigned_ints_of_bytes ~amount:(Z.to_int amount) values
      | _ -> ret SVArr.AllUndef)
  | Array { chunk = m_chunk; values } when Chunk.equal m_chunk chunk ->
      let+ () = SVArr.learn_chunk ~chunk ~size values in
      values
  | Array _ -> ret SVArr.AllUndef

(* 930-940. The tree has found the window wholly owned. *)
let load n ~lo:_ ~hi:_ ~chunk =
  let open Delayed.Syntax in
  if Perm.Infix.(n.min_perm >=% Readable) then
    let* sval = decode ~chunk:(of_port chunk) n.mem_val in
    let+ value = SVal.to_gil_expr sval in
    Ok value
  else DR.error "load: the permission does not let it read"

(** {1 Writing} *)

(* 488-504 *)
let encode ~(perm : Perm.t) ~(chunk : Chunk.t) (sval : SVal.t) =
  let value =
    match (sval, chunk) with
    | ( SVint _,
        (Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned | Mint32) )
    | SVlong _, Mint64
    | SVsingle _, Mfloat32
    | SVfloat _, Mfloat64 -> sval
    | SVlong _, Mptr when Compcert.Archi.ptr64 -> sval
    | SVint _, Mptr when not Compcert.Archi.ptr64 -> sval
    | Sptr _, c when Chunk.could_be_ptr c -> sval
    | _ -> SUndefined
  in
  make_owned ~perm ~mem_val:(Single { chunk; value })

(* The permission is the overwritten node's ([with_perm_of]). The value's kind
   is known: it is read above the map ([MonadicSMemory]). *)
let store ~chunk value =
  match NSVal.of_gil_expr_almost_concrete value with
  | Some (sval, []) ->
      DR.ok (encode ~perm:Perm.Freeable ~chunk:(of_port chunk) sval)
  | _ -> Fmt.failwith "GC_Node.store: %a has no known kind" Expr.pp value

(** {1 Permissions}

    What the block asks of them ([GC_Choices.permissions]) *)

let exact_perm n = Option.map ValueTranslation.string_of_permission n.exact_perm
let at_least perm n = Perm.Infix.(n.min_perm >=% perm)

(* 958-960: a stored leaf has the least permission of the window it replaces. *)
let with_perm_of ~old n =
  { n with min_perm = old.min_perm; exact_perm = Some old.min_perm }

(* 149-152 *)
let with_perm name n =
  let perm = ValueTranslation.permission_of_string name in
  { n with min_perm = perm; exact_perm = Some perm }

(* 154-168 *)
let with_perms_of_children n ~left ~right =
  let exact_perm =
    match (right.exact_perm, left.exact_perm) with
    | Some r, Some l when r == l -> Some r
    | _ -> None
  in
  { n with exact_perm; min_perm = Perm.min left.min_perm right.min_perm }

(** {1 The resources}

    The outs are the content and the permission's name
    ([Gillian-C/lib/MonadicSMemory.ml] 510-610); hole and zeros have the
    permission alone. *)

let perm_out n =
  Expr.string (ValueTranslation.string_of_permission_opt n.exact_perm)

let chunk_in = ValueTranslation.chunk_of_string
let perm_in = ValueTranslation.permission_of_string

let rm_hi (p : Sigs.node_pred) ~lo ~ins =
  let open Expr.Infix in
  match (p, ins) with
  | Single, [ Expr.Lit (String chunk) ] ->
      Some (lo + Expr.int (Chunk.size (chunk_in chunk)))
  | Array, [ size; Expr.Lit (String chunk) ] ->
      Some (lo + (Expr.int (Chunk.size (chunk_in chunk)) * size))
  | (Hole | Zeros), [ hi ] -> Some hi
  | _ -> None

let produce (p : Sigs.node_pred) ~lo ~ins ~outs =
  let open Delayed.Syntax in
  let hi () = Option.get (rm_hi p ~lo ~ins) in
  match (p, ins, outs) with
  | Single, [ Expr.Lit (String chunk) ], [ value; Expr.Lit (String perm) ] ->
      let+ sval = SVal.of_gil_expr_vanish value in
      (encode ~perm:(perm_in perm) ~chunk:(chunk_in chunk) sval, hi ())
  | Array, [ size; Expr.Lit (String chunk) ], [ values; Expr.Lit (String perm) ]
    ->
      let chunk = chunk_in chunk in
      let values = SVArr.of_gil_expr values in
      let+ () = SVArr.learn_chunk ~chunk ~size values in
      (make_owned ~perm:(perm_in perm) ~mem_val:(Array { chunk; values }), hi ())
  | Hole, [ hi ], [ Expr.Lit (String perm) ] ->
      Delayed.return
        (make_owned ~perm:(perm_in perm) ~mem_val:(Undef Totally), hi)
  | Zeros, [ hi ], [ Expr.Lit (String perm) ] ->
      Delayed.return (make_owned ~perm:(perm_in perm) ~mem_val:Zeros, hi)
  | _ ->
      Fmt.failwith "GC_Node.produce: ill-shaped %a: ins %a, outs %a"
        Sigs.pp_node_pred p (Fmt.Dump.list Expr.pp) ins (Fmt.Dump.list Expr.pp)
        outs

(* A hole or zeros is taken only from content that is syntactically that
   (1339-1352). *)
let consume (p : Sigs.node_pred) n ~lo ~hi ~ins =
  let open Delayed.Syntax in
  match (p, ins) with
  | Single, [ Expr.Lit (String chunk) ] ->
      let* sval = decode ~chunk:(chunk_in chunk) n.mem_val in
      let+ value = SVal.to_gil_expr sval in
      Ok [ value; perm_out n ]
  | Array, [ size; Expr.Lit (String chunk) ] ->
      let chunk = chunk_in chunk in
      let* values = decode_arr ~size ~chunk n.mem_val in
      let+ values = SVArr.to_gil_expr ~chunk ~range:(lo, hi) values in
      Ok [ values; perm_out n ]
  | (Hole | Zeros), [ _ ] -> (
      match (p, n.mem_val) with
      | Hole, Undef Totally | Zeros, Zeros -> DR.ok [ perm_out n ]
      | _ -> DR.error "consume: wrong memory value")
  | _ ->
      Fmt.failwith "GC_Node.consume: ill-shaped %a: ins %a" Sigs.pp_node_pred p
        (Fmt.Dump.list Expr.pp) ins

(** Whether the node describes its whole window; where it does not, its children
    do (1049-1052). *)
let describes n =
  match n.mem_val with
  | Undef Partially -> false
  | _ -> true

let type_fact (x, t) = Expr.Infix.(Expr.typeof x == Expr.type_ t)

(* 1053-1082 *)
let export n ~lo ~hi =
  let chunk_e chunk = Expr.string (ValueTranslation.string_of_chunk chunk) in
  let perm = perm_out n in
  let hole = (lo, Sigs.Hole, [ hi ], [ perm ]) in
  let zeros = (lo, Sigs.Zeros, [ hi ], [ perm ]) in
  match n.mem_val with
  | Undef Partially -> failwith "GC_Node.export: a partially undef node"
  | Undef Totally | Array { values = AllUndef; _ } -> (hole, [])
  | Zeros | Array { values = AllZeros; _ } -> (zeros, [])
  | Single { chunk; value } ->
      let value, types = NSVal.to_gil_expr value in
      ( (lo, Sigs.Single, [ chunk_e chunk ], [ value; perm ]),
        List.map type_fact types )
  | Array { chunk; values } ->
      let size = Expr.Infix.((hi - lo) / Chunk.size_expr chunk) in
      let values, learned =
        SVArr.to_gil_expr_undelayed ~range:(lo, hi) values ~chunk
      in
      ((lo, Sigs.Array, [ size; chunk_e chunk ], [ values; perm ]), learned)

let assertions n ~lo ~hi = [ fst (export n ~lo ~hi) ]

let assertions_others n ~lo ~hi =
  List.map (fun f -> Asrt.Pure f) (snd (export n ~lo ~hi))

(** {1 Variables and substitution} *)

(* An array's variables are not reported (511-513). *)
let lvars n =
  match n.mem_val with
  | Single { value; _ } -> SVal.lvars value
  | _ -> SS.empty

(* 515-518 *)
let alocs n =
  match n.mem_val with
  | Single { value; _ } -> SVal.alocs value
  | Array { values = Arr e; _ } -> Expr.alocs e
  | _ -> SS.empty

(* 520-529 *)
let substitution ~le_subst n =
  let mem_val =
    match n.mem_val with
    | Single s -> Single { s with value = SVal.substitution ~le_subst s.value }
    | Array a -> Array { a with values = SVArr.subst ~le_subst a.values }
    | u -> u
  in
  { n with mem_val }

let is_concrete n =
  match n.mem_val with
  | Zeros | Undef _ | Array { values = AllUndef | AllZeros; _ } -> true
  | Single { value = SUndefined; _ } -> true
  | Single
      { value = Sptr (_, e) | SVint e | SVlong e | SVsingle e | SVfloat e; _ }
  | Array { values = Arr e; _ } -> Expr.is_concrete e
