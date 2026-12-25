(** The checks of a capability before memory is touched ([CheriAuthorise.v]).

    An action is given a capability where the memory below takes a pointer. Its
    tag, its permissions, its bounds and the alignment are tested first, in that
    order, and the first test that fails is the error. What is below sees the
    pointer. *)

open Cse_concrete.Val
open Cse_concrete.ProgramAdder
open CapValue
open CheriActions

(** The [n] bytes from the cursor are inside the bounds, and no number changes
    modulo 2^64 below ([cap_covers]). *)
let covers n (c : cap) =
  let open Z.Compare in
  let o = ofs c in
  let hi = Z.add o n in
  c.base <= o
  && hi <= Z.add c.base c.length
  && Z.zero <= o && hi <= CheriConfig.modulus && n < CheriConfig.modulus

(** The capability [t] may be written through [c] ([cap_may_store]). *)
let may_store (t : cap) (c : cap) = not (t.tag && not c.cap_store)

(** [cap_may_store_local] *)
let may_store_local t (c : cap) = not (tagged_local t && not c.cap_store_local)

(** {1 The chains of tests} *)

(** [cread_tests] *)
let read_tests n (c : cap) =
  [
    (c.tag, "TagViolation");
    (c.load, "PermitLoadViolation");
    (covers n c, "LengthViolation");
  ]

(** [cwrite_tests], with the tests [stored] on what is written *)
let write_tests n stored (c : cap) =
  ((c.tag, "TagViolation") :: (c.store, "PermitStoreViolation") :: stored)
  @ [ (covers n c, "LengthViolation") ]

(** [ccap_tests] *)
let cap_tests t c =
  [
    (may_store t c, "PermitStoreCapViolation");
    (may_store_local t c, "PermitStoreLocalCapViolation");
  ]

(** {1 The capability an action is given} *)

(** [ccap_or_null]: [null] at NULL. Any other value is no address at all. *)
let cap_or_null v ~null k =
  match cap_of v with
  | Some c -> k c
  | None -> if is_null v then null () else fail "Type"

(** [cwith_cap]: NULL has no tag *)
let with_cap v k = cap_or_null v ~null:(fun () -> fail "TagViolation") k

let ptr_of (c : cap) = VPtr (block c, ofs c)

(** {1 Allocation} *)

(** [new_cap]: the whole block, with every permission *)
let new_cap block ofs length : cap =
  {
    tag = true;
    ptr = (block, ofs);
    base = Z.zero;
    length;
    load = true;
    cap_load = true;
    store = true;
    cap_store = true;
    cap_store_local = true;
    global = true;
  }

(** [calloc]: a size that does not change modulo 2^64 *)
let alloc = function
  | VInt n when Z.leq Z.zero n && Z.lt n CheriConfig.modulus ->
      Do
        ( Actions.Alloc,
          [ VInt n ],
          function
          | [ VPtr (b, o) ] -> Ret (true, [ VCap (new_cap b o n) ])
          | outs -> Ret (true, outs) )
  | _ -> fail "Type"

(** {1 Loads and stores} *)

let chunk_named = function
  | VString str -> CheriConfig.chunk_of_string str
  | _ -> None

let width ch = Z.of_int (Chunk.size ch)
let is_cap_chunk ch = Chunk.equal ch CheriConfig.cap_chunk

(** [caligned], asked of the capability's chunk alone *)
let aligned ch c = (ListPayload.aligned (ofs c) ch, "BadAddressViolation")

(** [cload_answer]: what was loaded, untagged if it is a capability and [c] may
    not load one *)
let load_answer ch (c : cap) = function
  | [ v ] when is_cap_chunk ch && not c.cap_load -> [ val_untag v ]
  | outs -> outs

(** [cload] *)
let load va vch =
  match chunk_named vch with
  | None -> fail "Type"
  | Some ch ->
      with_cap va (fun c ->
          checks
            (read_tests (width ch) c @ [ aligned ch c ])
            (fun () ->
              Do
                ( Actions.Load,
                  [ ptr_of c; vch ],
                  fun outs -> Ret (true, load_answer ch c outs) )))

let is_number = function
  | VInt _ | VNat _ -> true
  | _ -> false

(** [value_fits]: the capability's chunk stores a capability, NULL and
    undefined; another one a number, undefined, and at one byte a fragment *)
let value_fits ch v =
  if is_cap_chunk ch then Option.is_some (cap_of v) || is_null v || is_undef v
  else is_undef v || is_number v || (Chunk.size ch = 1 && is_fragment v)

(** [cstore] *)
let store va v vch =
  match chunk_named vch with
  | Some ch when value_fits ch v ->
      with_cap va (fun c ->
          let stored =
            match cap_of v with
            | Some t -> cap_tests t c
            | None -> []
          in
          checks
            (write_tests (width ch) stored c @ [ aligned ch c ])
            (fun () -> pass Actions.Store [ ptr_of c; v; vch ]))
  | _ -> fail "Type"

(** {1 The move} *)

(** [cmove_tags]: by the source's permission, then the destination's *)
let move_tags ~(src : cap) ~(dst : cap) : Actions.move_tags =
  if not src.cap_load then Clear
  else if not dst.cap_store then Refuse
  else if not dst.cap_store_local then Refuse_local
  else Keep

(** The size of a window, which is tested before any capability: of no byte,
    nothing else is looked at. *)
let with_size vn k =
  match vn with
  | VInt n when Z.equal n Z.zero -> Ret (true, [])
  | VInt n when Z.gt n Z.zero -> k n
  | _ -> fail "Type"

(** The capability [v], if [n] bytes may be written through it *)
let with_written v n k =
  with_cap v (fun c -> checks (write_tests n [] c) (fun () -> k c))

(** [cmove]: a load from the source, then a store to the destination, of [n]
    bytes *)
let move vd vs vn =
  with_size vn (fun n ->
      with_cap vs (fun src ->
          checks (read_tests n src) (fun () ->
              with_written vd n (fun dst ->
                  pass
                    (Actions.Move (move_tags ~src ~dst))
                    [ ptr_of dst; ptr_of src; vn ]))))

(** {1 The store of zeros} *)

(** [cstore_zeros]: what a move asks of its destination. A zero is no
    capability, so no permission to store one is asked for. *)
let store_zeros v vn =
  with_size vn (fun n ->
      with_written v n (fun c -> pass Actions.Store_zeros [ ptr_of c; vn ]))

(** {1 The checked actions} *)

(** [cprogram] *)
let program (a : Actions.checked_action) vs =
  match (a, vs) with
  | Checked_load, [ va; vch ] -> load va vch
  | Checked_store, [ va; v; vch ] -> store va v vch
  | Checked_alloc, [ vn ] -> alloc vn
  | Checked_move, [ vd; vs; vn ] -> move vd vs vn
  | Checked_store_zeros, [ v; vn ] -> store_zeros v vn
  | _ -> fail "Type"
