(** The checks of a capability before memory is touched ([CheriAuthorise.v]).

    An action is given a capability where the memory below takes a pointer. Its
    tag, its permissions, its bounds and the alignment are tested first, in that
    order, and the first test that fails is the error. What is below sees the
    pointer.

    Each test that the path does not decide takes both sides, so a capability
    with an unknown field gives one error of each kind that it may have. *)

open Gil_syntax
open Monadic
open CapValue
open CheriActions

let modulus = Expr.int_z CheriConfig.modulus

(** The [n] bytes from the cursor are inside the bounds, and no number changes
    modulo 2^64 below ([scap_covers]). *)
let covers n c =
  let open Expr.Infix in
  let hi = ofs c + n in
  base c <= ofs c
  && hi <= base c + length c
  && Expr.zero_i <= ofs c
  && hi <= modulus && n < modulus

(** The capability [t] may be written through [c] ([scap_may_store]). *)
let may_store t c = Expr.Infix.(not (tag t && not (perm CPCapStore c)))

(** [scap_may_store_local] *)
let may_store_local t c =
  Expr.Infix.(not (tagged_local t && not (perm CPCapStoreLocal c)))

(** {1 The chains of tests} *)

(** [sread_tests] *)
let read_tests n c =
  [
    (tag c, "TagViolation");
    (perm CPLoad c, "PermitLoadViolation");
    (covers n c, "LengthViolation");
  ]

(** [swrite_tests], with the tests [stored] on what is written *)
let write_tests n stored c =
  ((tag c, "TagViolation") :: (perm CPStore c, "PermitStoreViolation") :: stored)
  @ [ (covers n c, "LengthViolation") ]

(** [scap_tests] *)
let cap_tests t c =
  [
    (may_store t c, "PermitStoreCapViolation");
    (may_store_local t c, "PermitStoreLocalCapViolation");
  ]

(** {1 The capability an action is given} *)

(** [scap_or_null]: [null] at NULL. Any other value is no address at all. *)
let cap_or_null v ~null k =
  by_kind
    [ (is_null v, null); (is_cap v, fun () -> k v) ]
    ~none:(fun () -> refuse "Type")

(** [swith_cap]: NULL has no tag *)
let with_cap v k = cap_or_null v ~null:(fun () -> refuse "TagViolation") k

(** {1 Allocation} *)

(** [new_cap]: the whole block, with every permission. The Rocq names the answer
    by a variable and gives each field by an equality; a list can be written
    down. *)
let new_cap ptr size =
  build (function
    | Tag | Perm _ -> Expr.true_
    | Ptr -> ptr
    | Base -> Expr.zero_i
    | Length -> size)

(** {1 Loads and stores} *)

let width ch = Expr.int (Chunk.size ch)
let is_cap_chunk ch = Chunk.equal ch CheriConfig.cap_chunk

(** [saligned], asked of the capability's chunk alone *)
let aligned ch c = (ListPayload.aligned (ofs c) ch, "BadAddressViolation")

(** What a program does with the chunk that [ech] names. A chunk is named by a
    literal: without one, the program gives up. *)
let with_chunk (ech : Expr.t) k =
  match ech with
  | Lit (String str) -> (
      match CheriConfig.chunk_of_string str with
      | Some ch -> k ch
      | None -> refuse "Type")
  | Lit _ | EList _ -> refuse "Type"
  | _ -> DR.error (Abort "the chunk is not a literal")

(** [splain_fits], a test for each kind: what a chunk that is not the
    capability's stores beside undefined is a number, and at one byte a fragment
*)
let plain_fits ch v =
  is_int v :: (if Chunk.size ch = 1 then [ is_fragment v ] else [])

(** {1 The checked actions} *)

(** [smove]'s last tests: by the source's permission, then the destination's *)
let move_tags ~src ~dst (k : Actions.move_tags -> 'a Delayed.t) : 'a Delayed.t =
  let ask p c ~no yes =
    Fast.branch_on (perm p c) ~then_:yes ~else_:(fun () -> k no)
  in
  ask CPCapLoad src ~no:Clear (fun () ->
      ask CPCapStore dst ~no:Refuse (fun () ->
          ask CPCapStoreLocal dst ~no:Refuse_local (fun () -> k Keep)))

module Make (M : BELOW) = struct
  open DR.Syntax

  let below a s args = lift_below (M.run a s args)

  (** [salloc]: a size that does not change modulo 2^64 *)
  let alloc s size =
    let fits =
      all
        [
          (fun () -> has_type size IntType);
          (fun () -> Expr.Infix.(Expr.zero_i <= size && size < modulus));
        ]
    in
    checks
      [ (fits, "Type") ]
      (fun () ->
        let++ s, outs = below Alloc s [ size ] in
        match outs with
        | [ ptr ] -> (s, [ new_cap ptr size ])
        | outs -> (s, outs))

  (** [sload_answer]: what was loaded, untagged if it is a capability and [c]
      may not load one *)
  let load_answer ch c v =
    if not (is_cap_chunk ch) then Delayed.return v
    else
      Fast.branch_on (perm CPCapLoad c)
        ~then_:(fun () -> Delayed.return v)
        ~else_:(fun () ->
          if_cap v
            (fun () -> Delayed.return (untag v))
            ~other:(fun () -> Delayed.return v))

  (** [sload] *)
  let load s a ech =
    with_chunk ech (fun ch ->
        with_cap a (fun c ->
            checks
              (read_tests (width ch) c @ [ aligned ch c ])
              (fun () ->
                let** s, outs = below Load s [ field Ptr c; ech ] in
                match outs with
                | [ v ] ->
                    Delayed.map (load_answer ch c v) (fun v -> Ok (s, [ v ]))
                | outs -> DR.ok (s, outs))))

  (** [sstore], by the kinds of value that the chunk stores ([sstore_fits]): the
      capability's stores a capability, which is asked for its tag, and NULL;
      another a number, and at one byte a fragment; and each undefined, which
      the memory below knows as [undefined] alone. *)
  let store s a v ech =
    with_chunk ech (fun ch ->
        let fits ?(stored = fun _ -> []) v () =
          with_cap a (fun c ->
              checks
                (write_tests (width ch) (stored c) c @ [ aligned ch c ])
                (fun () -> below Store s [ field Ptr c; v; ech ]))
        in
        let kinds =
          if is_cap_chunk ch then
            [ (is_null v, fits v); (is_cap v, fits ~stored:(cap_tests v) v) ]
          else List.map (fun test -> (test, fits v)) (plain_fits ch v)
        in
        by_kind
          ((is_undef v, fits (Lit Undefined)) :: kinds)
          ~none:(fun () -> refuse "Type"))

  (** The size [n] of a window, which is tested before any capability: of no
      byte, nothing else is looked at. *)
  let with_size s n k =
    let is_size =
      all
        [
          (fun () -> has_type n IntType);
          (fun () -> Expr.Infix.(Expr.zero_i <= n));
        ]
    in
    checks
      [ (is_size, "Type") ]
      (fun () ->
        Fast.branch_on
          Expr.Infix.(Expr.zero_i < n)
          ~else_:(fun () -> DR.ok (s, []))
          ~then_:k)

  (** The capability [v], if [n] bytes may be written through it *)
  let with_written v n k =
    with_cap v (fun c -> checks (write_tests n [] c) (fun () -> k c))

  (** [smove]: a load from the source, then a store to the destination, of [n]
      bytes *)
  let move s dst src n =
    with_size s n (fun () ->
        with_cap src (fun src ->
            checks (read_tests n src) (fun () ->
                with_written dst n (fun dst ->
                    move_tags ~src ~dst (fun tags ->
                        below (Move tags) s [ field Ptr dst; field Ptr src; n ])))))

  (** [sstore_zeros]: what a move asks of its destination. A zero is no
      capability, so no permission to store one is asked for. *)
  let store_zeros s v n =
    with_size s n (fun () ->
        with_written v n (fun c -> below Store_zeros s [ field Ptr c; n ]))

  (** [sprogram] *)
  let execute (a : Actions.checked_action) s args =
    match (a, args) with
    | Checked_load, [ a; ech ] -> load s a ech
    | Checked_store, [ a; v; ech ] -> store s a v ech
    | Checked_alloc, [ size ] -> alloc s size
    | Checked_move, [ dst; src; n ] -> move s dst src n
    | Checked_store_zeros, [ v; n ] -> store_zeros s v n
    | _ -> refuse "Type"
end
