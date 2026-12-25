(* The checked actions and [free]. Each part is the example of its name in the
   Rocq (bot_theories/Stacks/Cheri/CheriAuthoriseChecks.v, CheriFreeChecks.v),
   run on both halves; what follows them has no closed form there.

   Those examples run the checks over CompCert's memory, and here they run over
   the capability's, so that some calls that end there in the block's own error
   end here in an answer: an access at the capability's chunk, which CompCert's
   block does not have, and one at a plain chunk at no multiple of its size,
   which it refuses. *)

open Cse_concrete.Val
open Both
open Conc.CapValue
module Authorise = Conc.CheriAuthorise

let z = Z.of_int
let int n = VInt (z n)
let load = Layer (Checked Checked_load)
let store = Layer (Checked Checked_store)
let alloc = Layer (Checked Checked_alloc)
let move = Layer (Checked Checked_move)
let store_zeros = Layer (Checked Checked_store_zeros)
let free = Layer Checked_free
let new_cap b n = Authorise.new_cap b Z.zero n
let modulus = Cheri_gil_lib.CheriConfig.modulus

(* two blocks of 32 bytes, and the capabilities of both *)
let c1 = new_cap "1" (z 32)
let c2 = new_cap "2" (z 32)
let one = run "one" empty alloc [ int 32 ] (Answers [ VCap c1 ])
let two = run "two" one alloc [ int 32 ] (Answers [ VCap c2 ])
let at_ofs o c = VCap (set_addr (z o) c)
let without p c = VCap (clear_perm p c)

let sub_err outs =
  Failed_below ([ VString "map-lookup err: sub"; VLoc "1" ] @ outs)

let each name cases =
  List.iteri
    (fun i (st, act, vs, expected) ->
      expect (Fmt.str "%s %d" name (i + 1)) st act vs expected)
    cases

let loads name cases =
  each name
    (List.map (fun (st, a, ch, r) -> (st, load, [ a; VString ch ], r)) cases)

let stores name cases =
  each name
    (List.map
       (fun (st, a, v, ch, r) -> (st, store, [ a; v; VString ch ], r))
       cases)

let done_ = Answers []
let answers v = Answers [ v ]
let undefined = answers VNull

(* {1 CheriAuthoriseChecks.v} *)

let () =
  each "alloc_answers"
    [
      (empty, alloc, [ int 32 ], answers (VCap c1));
      (one, alloc, [ int 32 ], answers (VCap c2));
      (empty, alloc, [ int 0 ], answers (VCap (new_cap "1" Z.zero)));
    ];
  each "alloc_errors"
    (List.map
       (fun v -> (empty, alloc, [ v ], Refused "Type"))
       [ int (-1); VInt modulus; VNat (z 32); VCap c1 ]);
  each "alloc_size_wraps"
    [
      (empty, alloc, [ VInt modulus ], Refused "Type");
      (empty, Below Alloc, [ VInt modulus ], answers (VPtr ("1", Z.zero)));
      (empty, Below Alloc, [ int 0 ], answers (VPtr ("1", Z.zero)));
    ]

(* 7 at offset 28, the last place of an [int32] *)
let store_7 name st =
  run name st store [ at_ofs 28 c1; int 7; VString "int32" ] done_

let stored = store_7 "store_then_load 1" one

let () =
  loads "store_then_load" [ (stored, at_ofs 28 c1, "int32", answers (int 7)) ];
  loads "load_address"
    [
      (stored, int 0, "int32", Refused "TagViolation");
      ( stored,
        VCap (untag (set_addr (z 28) c1)),
        "int32",
        Refused "TagViolation" );
      (stored, int 28, "int32", Refused "Type");
      (stored, VPtr ("1", z 28), "int32", Refused "Type");
      (stored, at_ofs 28 c1, "int128", Refused "Type");
    ];
  stores "store_address"
    [
      (one, int 0, int 7, "int32", Refused "TagViolation");
      (one, VCap (untag c1), int 7, "int32", Refused "TagViolation");
      (one, VPtr ("1", Z.zero), int 7, "int32", Refused "Type");
    ];
  loads "access_permissions, load"
    [
      (one, without CPLoad c1, "int32", Refused "PermitLoadViolation");
      (one, without CPStore c1, "int32", undefined);
    ];
  stores "access_permissions, store"
    [
      (one, without CPStore c1, int 7, "int32", Refused "PermitStoreViolation");
      (one, without CPLoad c1, int 7, "int32", done_);
    ];
  let narrow = set_bounds (z 8) (set_addr (z 8) c1) in
  let length = Refused "LengthViolation" in
  loads "bounds"
    [
      (one, at_ofs 32 c1, "int32", length);
      (one, at_ofs (-4) c1, "int32", length);
      (one, at_ofs 16 narrow, "int32", length);
      (one, at_ofs 4 narrow, "int32", length);
      (one, at_ofs 12 narrow, "int32", undefined);
    ];
  stores "bounds, store" [ (one, at_ofs 32 c1, int 7, "int32", length) ];
  loads "alignment"
    [
      (one, at_ofs 2 c1, "int32", undefined);
      (one, at_ofs 2 c1, "int16signed", undefined);
      (one, at_ofs 8 c1, "cap16", Refused "BadAddressViolation");
      (one, at_ofs 16 c1, "cap16", undefined);
    ];
  stores "alignment, store" [ (one, at_ofs 2 c1, int 7, "int32", done_) ];
  let c = set_addr (z 33) (clear_perm CPLoad c1) in
  loads "order"
    [
      (one, VCap (untag c), "int32", Refused "TagViolation");
      (one, VCap c, "int32", Refused "PermitLoadViolation");
      (one, at_ofs 33 c1, "int32", length);
      (one, at_ofs 24 c1, "cap16", length);
      (one, at_ofs 8 c1, "cap16", Refused "BadAddressViolation");
    ];
  (* NULL with another cursor is a capability without a tag. *)
  let next = { Conc.CheriOperations.null_cap with ptr = ("null", Z.one) } in
  let null_block _ =
    Gil_syntax.Expr.Lit (Loc Cheri_gil_lib.CheriConfig.null_block)
  in
  expect "load_address, NULL + 1" one load
    ~args:[ cap_expr null_block next; Gil_syntax.Expr.string "int32" ]
    [ VCap next; VString "int32" ]
    (Refused "TagViolation");
  loads "order_arguments, load" [ (one, int 0, "int128", Refused "Type") ];
  stores "order_arguments, store"
    [
      (two, int 0, VCap c2, "int32", Refused "Type");
      (two, int 0, int 7, "cap16", Refused "Type");
    ];
  (* a capability written with the offset 2^64, which is 0 to the memory below *)
  let c = { c1 with ptr = ("1", modulus); base = modulus; length = z 4 } in
  let failing tests =
    List.filter_map (fun (b, err) -> if b then None else Some err) tests
  in
  check "offset_wraps, the tests"
    (failing (Authorise.read_tests (z 4) c) = [ "LengthViolation" ]
    && failing (Authorise.write_tests (z 4) [] c) = [ "LengthViolation" ]);
  let p = VPtr ("1", modulus) in
  each "offset_wraps"
    [
      (one, load, [ VCap c; VString "int32" ], length);
      (one, Below Load, [ p; VString "int32" ], undefined);
      (one, store, [ VCap c; int 7; VString "int32" ], length);
      (one, Below Store, [ p; int 7; VString "int32" ], done_);
    ]

let () =
  let values =
    [
      int 7;
      VNat (z 7);
      VNull;
      VUndef;
      fragment (z 3) c1;
      VCap c1;
      int 0;
      VPtr ("1", Z.zero);
    ]
  in
  let fits name ch expected =
    let ch = Option.get (Cheri_gil_lib.CheriConfig.chunk_of_string ch) in
    check ("value_fits, " ^ name)
      (List.map (Authorise.value_fits ch) values = expected);
    (* the symbolic tests, on the forms that GIL has *)
    let holds (e : Gil_syntax.Expr.t) = Gil_syntax.Expr.(equal e true_) in
    let symbolic v =
      let e = expr_of (loc_in one.locs) v in
      holds (Symb.CheriActions.is_undef e)
      ||
      if Symb.CheriAuthorise.is_cap_chunk ch then
        holds (Symb.CapValue.is_cap e) || holds (Symb.CheriActions.is_null e)
      else List.exists holds (Symb.CheriAuthorise.plain_fits ch e)
    in
    check
      ("value_fits, symbolic, " ^ name)
      (List.for_all2
         (fun v r -> concrete_only v || symbolic v = r)
         values expected)
  in
  fits "cap16" "cap16" [ false; false; true; true; false; true; true; false ];
  fits "int8unsigned" "int8unsigned"
    [ true; true; true; true; true; false; true; false ];
  fits "int32" "int32" [ true; true; true; true; false; false; true; false ];
  (* The memory below refuses no value: one that does not fit is lost. *)
  List.iteri
    (fun i (v, read) ->
      let p = VPtr ("1", Z.zero) in
      let name = Fmt.str "stored_below %d" (i + 1) in
      let st =
        run (name ^ ", store") one (Below Store) [ p; v; VString "int32" ] done_
      in
      if concrete_only v then
        check
          (name ^ ", load, concrete")
          (equal_answer (answers read)
             (snd (conc_step st (Below Load) [ p; VString "int32" ])))
      else
        expect (name ^ ", load") st (Below Load) [ p; VString "int32" ]
          (answers read))
    (List.combine values
       [ int 7; int 7; VNull; VNull; VNull; VNull; int 0; VNull ]);
  loads "store_undefined, load" [ (one, VCap c1, "int32", undefined) ];
  let st =
    run "store_undefined" stored store
      [ at_ofs 28 c1; VNull; VString "int32" ]
      done_
  in
  loads "store_undefined" [ (st, at_ofs 28 c1, "int32", undefined) ];
  stores "store_unfit"
    [
      (one, VCap c1, VCap c2, "int32", Refused "Type");
      (one, VCap c1, int 7, "cap16", Refused "Type");
    ];
  let local = clear_perm CPGlobal c2 in
  stores "store_capability"
    [
      ( two,
        without CPCapStore c1,
        VCap c2,
        "cap16",
        Refused "PermitStoreCapViolation" );
      (two, without CPCapStore c1, VCap (untag c2), "cap16", done_);
      ( two,
        without CPCapStoreLocal c1,
        VCap local,
        "cap16",
        Refused "PermitStoreLocalCapViolation" );
      (two, without CPCapStoreLocal c1, VCap (untag local), "cap16", done_);
      (two, without CPCapStoreLocal c1, VCap c2, "cap16", done_);
      (two, VCap c1, VCap local, "cap16", done_);
    ];
  let no_local = set_addr (z 33) (clear_perm CPCapStoreLocal c1) in
  let no_cap = clear_perm CPCapStore no_local in
  let no_store = clear_perm CPStore no_cap in
  stores "store_order"
    (List.map
       (fun (a, err) -> (two, a, VCap local, "cap16", Refused err))
       [
         (VCap (untag no_store), "TagViolation");
         (VCap no_store, "PermitStoreViolation");
         (VCap no_cap, "PermitStoreCapViolation");
         (VCap no_local, "PermitStoreLocalCapViolation");
         (at_ofs 33 c1, "LengthViolation");
         (at_ofs 8 c1, "BadAddressViolation");
       ])

(* Undefined is two values in the Rocq, and in GIL [undefined] and [null]. A
   store takes each, written out or known by the path alone. *)
let () =
  let open Gil_syntax in
  let x = Expr.LVar "#x" in
  let stored_as (form, v, facts) =
    let st = { stored with pc = Monadic.Pc.(extend (copy stored.pc) facts) } in
    let args ofs ch =
      [ expr_of (loc_in st.locs) (at_ofs ofs c1); v; Expr.string ch ]
    in
    let name ch = Fmt.str "store_undefined, %s, at %s" form ch in
    List.iter
      (fun ch ->
        let st =
          run (name ch) st store ~args:(args 28 ch)
            [ at_ofs 28 c1; VNull; VString ch ]
            done_
        in
        loads (name ch) [ (st, at_ofs 28 c1, "int32", undefined) ])
      [ "int32"; "int8unsigned" ];
    expect (name "cap16") st store ~args:(args 16 "cap16")
      [ at_ofs 16 c1; VNull; VString "cap16" ]
      done_
  in
  let forms name v ty =
    List.iter stored_as
      [
        (name ^ " written out", v, []);
        (name ^ " by an equality", x, [ Expr.Infix.(x == v) ]);
        (name ^ " by its type", x, [ Expr.type_eq x ty ]);
      ]
  in
  forms "null" (Lit Null) NullType;
  forms "undefined" (Lit Undefined) UndefinedType

let () =
  let cap_chunk = Cheri_gil_lib.CheriConfig.cap_chunk in
  let c = clear_perm CPCapLoad c1 in
  let loaded name c v expected =
    check
      ("loaded_capability, " ^ name)
      (Authorise.load_answer cap_chunk c [ v ] = [ expected ]);
    let e = expr_of (loc_in two.locs) in
    let module Checks = Symb.CheriAuthorise.Make (Symb_stack.Below) in
    match
      Monadic.Delayed.resolve ~curr_pc:two.pc
        (Checks.load_answer cap_chunk (e (VCap c)) (e v))
    with
    | [ b ] ->
        check
          ("loaded_capability, symbolic, " ^ name)
          (Gil_syntax.Expr.equal (Monadic.Branch.value b) (e expected))
    | _ -> check ("loaded_capability, symbolic, " ^ name) false
  in
  loaded "untagged" c (VCap c2) (VCap (untag c2));
  loaded "undefined" c VNull VNull;
  loaded "as it was" c1 (VCap c2) (VCap c2)

let freed = run "freed" one (Below Free) [ VPtr ("1", Z.zero) ] done_
let after_free = sub_err [ VString "free sub: use after free" ]

let () =
  loads "load_below"
    [ (freed, VCap c1, "int32", after_free); (empty, VCap c1, "int32", Missed) ];
  let two_stored = store_7 "two_stored" two in
  let st =
    run "move_copies 1" two_stored move [ VCap c2; VCap c1; int 32 ] done_
  in
  loads "move_copies" [ (st, at_ofs 28 c2, "int32", answers (int 7)) ];
  let moves name = each name in
  moves "move_size"
    [
      (two, move, [ VCap c2; VCap c1; int (-1) ], Refused "Type");
      (two, move, [ VCap c2; VCap c1; VNat (z 4) ], Refused "Type");
      (two, move, [ int 0; int 0; int 0 ], done_);
      (two, move, [ int 0; VCap c1; int 1 ], Refused "TagViolation");
    ];
  moves "move_errors"
    [
      ( two,
        move,
        [ VCap c2; without CPLoad c1; int 4 ],
        Refused "PermitLoadViolation" );
      ( two,
        move,
        [ without CPStore c2; VCap c1; int 4 ],
        Refused "PermitStoreViolation" );
      ( two,
        move,
        [ without CPStore c2; without CPLoad c1; int 4 ],
        Refused "PermitLoadViolation" );
      (two, move, [ VCap c2; at_ofs 1 c1; int 32 ], Refused "LengthViolation");
      (two, move, [ at_ofs 1 c2; VCap c1; int 32 ], Refused "LengthViolation");
      (two, move, [ at_ofs 1 c2; at_ofs 3 c1; int 5 ], done_);
    ];
  let s = set_addr (z 29) (clear_perm CPLoad c1) in
  let d = set_addr (z 29) (clear_perm CPStore c2) in
  moves "move_order"
    (List.map
       (fun (dst, src, n, err) -> (two, move, [ dst; src; n ], Refused err))
       [
         (int 0, int 0, VNat (z 4), "Type");
         (int 0, int 0, int (-1), "Type");
         (VPtr ("2", Z.zero), VCap (untag s), int 4, "TagViolation");
         (int 0, VCap s, int 4, "PermitLoadViolation");
         (int 0, at_ofs 29 c1, int 4, "LengthViolation");
         (VCap (untag d), VCap c1, int 4, "TagViolation");
         (VCap d, VCap c1, int 4, "PermitStoreViolation");
       ]);
  let p b = VPtr (b, Z.zero) in
  moves "move_size_wraps"
    [
      ( two,
        move,
        [ VCap (new_cap "2" modulus); VCap (new_cap "1" modulus); VInt modulus ],
        Refused "LengthViolation" );
      (two, Below (Move Keep), [ p "2"; p "1"; VInt modulus ], done_);
    ];
  let far b = VPtr (b, modulus) in
  let c b = VCap { c1 with ptr = (b, modulus); base = modulus; length = z 4 } in
  moves "move_offset_wraps"
    [
      (two, move, [ c "2"; VCap c1; int 4 ], Refused "LengthViolation");
      (two, move, [ VCap c2; c "1"; int 4 ], Refused "LengthViolation");
      (two, Below (Move Keep), [ far "2"; far "1"; int 16 ], done_);
    ];
  let s = set_addr (z 29) (clear_perm CPStore c1) in
  let wide = VCap (new_cap "1" modulus) in
  each "store_zeros_order"
    (List.map
       (fun (dst, n, err) -> (one, store_zeros, [ dst; n ], Refused err))
       [
         (int 0, VNat (z 4), "Type");
         (int 0, int (-1), "Type");
         (VCap (untag s), int 4, "TagViolation");
         (VCap s, int 4, "PermitStoreViolation");
         (at_ofs 29 c1, int 4, "LengthViolation");
         (wide, VInt modulus, "LengthViolation");
         (c "1", int 4, "LengthViolation");
       ]);
  each "store_zeros_wraps"
    [
      (one, Below Store_zeros, [ p "1"; VInt modulus ], done_);
      (one, Below Store_zeros, [ far "1"; int 16 ], done_);
    ];
  let no = clear_perm in
  List.iteri
    (fun i (src, dst, (tags : Actions.move_tags)) ->
      check
        (Fmt.str "move_tags_table %d" (i + 1))
        (Actions.equal_move_tags (Authorise.move_tags ~src ~dst) tags);
      let e c = expr_of (loc_in two.locs) (VCap c) in
      let symbolic =
        Monadic.Delayed.resolve ~curr_pc:two.pc
          (Symb.CheriAuthorise.move_tags ~src:(e src) ~dst:(e dst)
             Monadic.Delayed.return)
      in
      check
        (Fmt.str "move_tags_table %d, symbolic" (i + 1))
        (List.map Monadic.Branch.value symbolic = [ tags ]))
    [
      (c1, c2, Keep);
      (no CPCapLoad c1, c2, Clear);
      (no CPCapLoad c1, no CPCapStore c2, Clear);
      (c1, no CPCapStore c2, Refuse);
      (c1, no CPCapStore (no CPCapStoreLocal c2), Refuse);
      (c1, no CPCapStoreLocal c2, Refuse_local);
    ]

(* {1 CheriFreeChecks.v} *)

let block_of n =
  run (Fmt.str "block %d" n) empty alloc
    [ int n ]
    (answers (VCap (new_cap "1" (z n))))

let cap_of_size n = VCap (new_cap "1" (z n))
let freed_cap c = answers (VCap (untag c))
let logical = Refused "logical"

let () =
  List.iter
    (fun n ->
      let c = new_cap "1" (z n) in
      let name = Fmt.str "free_answers %d" n in
      let st = run name (block_of n) free [ VCap c ] (freed_cap c) in
      check (name ^ ", memory")
        (Conc_stack.(Fmt.to_to_string pp) st.conc
        = Conc_stack.(Fmt.to_to_string pp)
            (fst (conc_step (block_of n) (Below Free) [ VPtr ("1", Z.zero) ]))))
    [ 0; 1; 32 ];
  each "free_twice"
    [
      (freed, free, [ VCap c1 ], Refused "after");
      (freed, free, [ VCap (untag c1) ], Refused "TagViolation");
      ( freed,
        free,
        [ cap_of_size 0 ],
        sub_err [ VString "free err: double free" ] );
    ];
  let st =
    run "free_one_of_two 1" two store [ VCap c2; int 7; VString "int32" ] done_
  in
  let st = run "free_one_of_two 2" st free [ VCap c1 ] (freed_cap c1) in
  loads "free_one_of_two"
    [
      (st, VCap c2, "int32", answers (int 7)); (st, VCap c1, "int32", after_free);
    ];
  each "free_null" [ (one, free, [ int 0 ], answers (int 0)) ];
  each "free_argument"
    [
      (one, free, [ VPtr ("1", Z.zero) ], Refused "Type");
      (one, free, [ int 1 ], Refused "Type");
      (one, free, [], Refused "Type");
    ];
  each "free_cursor"
    [
      (one, free, [ at_ofs 4 c1 ], logical);
      (one, free, [ at_ofs (-4) c1 ], logical);
      (one, free, [ at_ofs 0 (set_addr (z 4) c1) ], freed_cap c1);
    ];
  each "free_permission"
    [ (one, free, [ without CPStore c1 ], freed_cap (clear_perm CPStore c1)) ];
  each "free_length"
    (List.map
       (fun n -> (one, free, [ cap_of_size n ], logical))
       [ 0; 16; 31; 33; 64 ]
    @ [
        (one, free, [ VCap (set_bounds (z 16) c1) ], logical);
        (one, free, [ VCap (set_bounds (z 32) c1) ], freed_cap c1);
        (block_of 0, free, [ cap_of_size 5 ], Refused "after");
      ]);
  (* the length 2^64 + 32, which is 32 to the memory below *)
  let c = new_cap "1" (Z.add modulus (z 32)) in
  each "free_length_wraps" [ (one, free, [ VCap c ], logical) ];
  let co, _, outs =
    Cse_concrete.ProgramAdder.run Conc_below.step one.conc one.conc
      (Conc.CheriFree.free_sized { c with ptr = (key "1", Z.zero) })
  in
  check "free_length_wraps, without the test"
    (co = Cout_ok && List.map (on_blocks number) outs = [ VCap (untag c) ]);
  each "free_order"
    [
      (one, free, [ VCap (untag (set_addr (z 4) c)) ], Refused "TagViolation");
      (freed, free, [ at_ofs 4 c1 ], logical);
    ];
  each "free_partial"
    [
      (half, free, [ cap_of_size 32 ], Missed);
      (half, free, [ cap_of_size 16 ], logical);
      (empty, free, [ cap_of_size 32 ], Missed);
    ];
  check "free_partial, the state kept"
    (let mu, _ = conc_step half free [ cap_of_size 32 ] in
     mu == half.conc)

(* [live_free]: a capability at the start reaches the block's own [free] exactly
   when its length is the block's size. *)
let () =
  for n = 0 to 40 do
    let st = block_of n in
    for l = 0 to 40 do
      let expected =
        if l = n then freed_cap (new_cap "1" (z l))
        else if n = 0 then Refused "after"
        else logical
      in
      expect (Fmt.str "live_free %d %d" n l) st free [ cap_of_size l ] expected
    done
  done

(* {1 Unknowns}

   Only the symbolic half has them. Each path of an action knows the test that it
   passed or failed. *)

let () =
  let open Gil_syntax in
  let open Expr.Infix in
  let lv x = Expr.LVar x and i = Expr.int in
  let cap
      ?(st = one)
      ?(tag = Expr.true_)
      ?(ofs = i 0)
      ?(length = i 32)
      ?(perm = Expr.true_)
      () =
    Expr.EList
      [
        tag;
        EList [ loc_in st.locs "1"; ofs ];
        i 0;
        length;
        perm;
        perm;
        perm;
        perm;
        perm;
        perm;
      ]
  in
  let o = lv "#o" and n = lv "#n" and t = lv "#t" and p = lv "#p" in
  let int32 = Expr.string "int32" in
  let seven = Expr.EList [ Expr.string "int"; i 7 ] in
  let inside = i 0 <= o && o + i 4 <= i 32 in
  let access = [ ("ok", inside); ("LengthViolation", not inside) ] in
  let ofs = [ ("#o", Type.IntType) ] in
  paths "load, unknown cursor" one ~types:ofs load
    [ cap ~ofs:o (); int32 ]
    access;
  paths "store, unknown cursor" one ~types:ofs store
    [ cap ~ofs:o (); seven; int32 ]
    access;
  paths "load, unknown tag" one
    ~types:[ ("#t", BooleanType) ]
    load
    [ cap ~tag:t (); int32 ]
    [ ("ok", t); ("TagViolation", not t) ];
  paths "load, unknown permission" one
    ~types:[ ("#p", BooleanType) ]
    load
    [ cap ~perm:p (); int32 ]
    [ ("ok", p); ("PermitLoadViolation", not p) ];
  let unknown_int = [ ("#n", Type.IntType) ] in
  paths "alloc, unknown size" empty ~types:unknown_int alloc [ n ]
    [
      ("ok", i 0 <= n && n < Expr.int_z modulus);
      ("Type", not (i 0 <= n && n < Expr.int_z modulus));
    ];
  paths "move, unknown size" two ~types:unknown_int move
    [
      expr_of (loc_in two.locs) (VCap c2);
      expr_of (loc_in two.locs) (VCap c1);
      n;
    ]
    [
      ("ok", i 0 <= n && n <= i 32);
      ("Type", n < i 0);
      ("LengthViolation", i 32 < n);
    ];
  let c = expr_of (loc_in one.locs) (VCap c1) in
  paths "store_zeros, unknown size" one ~types:unknown_int store_zeros [ c; n ]
    [
      ("ok", i 0 <= n && n <= i 32);
      ("Type", n < i 0);
      ("LengthViolation", i 32 < n);
    ];
  paths "store_zeros, unknown size and cursor" one ~types:(ofs @ unknown_int)
    store_zeros
    [ cap ~ofs:o (); n ]
    [
      ("ok", i 0 <= n && (n == i 0 || (i 0 <= o && o + n <= i 32)));
      ("Type", n < i 0);
      ("LengthViolation", i 0 < n && not (i 0 <= o && o + n <= i 32));
    ];
  paths "store_zeros, unknown permission" one
    ~types:[ ("#p", BooleanType) ]
    store_zeros
    [ cap ~perm:p (); i 4 ]
    [ ("ok", p); ("PermitStoreViolation", not p) ];
  (* two blocks under names that one formula of the path resolves, which the map
     does not read *)
  let named x c =
    match expr_of (loc_in two.locs) (VCap c) with
    | EList (tag :: EList [ _; o ] :: rest) ->
        Expr.EList (tag :: EList [ lv x; o ] :: rest)
    | _ -> assert false
  in
  paths "move, blocks by other names" two
    ~facts:[ lv "#d" == loc_in two.locs "2" && lv "#s" == loc_in two.locs "1" ]
    ~types:[ ("#d", ObjectType); ("#s", ObjectType) ]
    move
    [ named "#d" c2; named "#s" c1; i 16 ]
    [ ("ok", Expr.true_) ];
  paths "store_zeros, a block by another name" two
    ~facts:[ lv "#d" == loc_in two.locs "2" ]
    ~types:[ ("#d", ObjectType) ]
    store_zeros
    [ named "#d" c2; i 16 ]
    [ ("ok", Expr.true_) ];
  paths "free, unknown cursor" one ~types:ofs free
    [ cap ~ofs:o () ]
    [ ("ok", o == i 0); ("logical", not (o == i 0)) ];
  paths "free, unknown length" one ~types:unknown_int free
    [ cap ~length:n () ]
    [ ("ok", n == i 32); ("logical", not (n == i 32)) ];
  let st = block_of 0 in
  paths "free, unknown length of an empty block" st ~types:unknown_int free
    [ cap ~st ~length:n () ]
    [
      ("ok", n == i 0);
      ("logical", n < i 0 || Expr.int_z modulus <= n);
      ("after", i 0 < n);
    ];
  (* a stored capability of unknown tag and scope *)
  let g = lv "#g" in
  let stored_cap =
    Expr.EList
      [ t; EList [ loc_in one.locs "1"; i 0 ]; i 0; i 32; p; p; p; p; p; g ]
  in
  let bools = List.map (fun x -> (x, Type.BooleanType)) [ "#t"; "#p"; "#g" ] in
  let through c =
    [ expr_of (loc_in one.locs) (VCap c); stored_cap; Expr.string "cap16" ]
  in
  paths "store of an unknown capability" one ~types:bools store
    (through (clear_perm CPCapStore c1))
    [ ("ok", not t); ("PermitStoreCapViolation", t) ];
  paths "store of an unknown capability, no local store" one ~types:bools store
    (through (clear_perm CPCapStoreLocal c1))
    [ ("ok", not (t && not g)); ("PermitStoreLocalCapViolation", t && not g) ];
  (* Two unknown permissions that a fact of the path ties to each other. The move
     asks for the second under what it learned of the first, which goes to the
     solver with it: see [CheriActions.Fast]. *)
  let q = lv "#q" and l = lv "#l" in
  let with_perms c given =
    match expr_of (loc_in two.locs) (VCap c) with
    | EList fields ->
        Expr.EList
          (List.mapi
             (fun k e -> Option.value (List.assoc_opt k given) ~default:e)
             fields)
    | _ -> assert false
  in
  let position f = Symb.CapValue.(position (Perm f)) in
  paths "move, two unknown permissions in one list" two
    ~facts:[ l == Expr.EList [ p; q ] ]
    ~types:[ ("#p", BooleanType); ("#q", BooleanType); ("#l", ListType) ]
    move
    [
      with_perms c2 [ (position CPCapStore, q) ];
      with_perms c1 [ (position CPLoad, p) ];
      i 16;
    ]
    [ ("ok", p); ("PermitLoadViolation", not p) ];
  paths "load at an unknown chunk" one
    ~types:[ ("#c", StringType) ]
    load
    [ cap (); lv "#c" ]
    [ ("abort", Expr.true_) ];
  (* An unknown address may be NULL, and an unknown value stored at the
     capability's chunk too: a path of each action knows it, beside the path
     that knows a capability. *)
  let x = lv "#x" in
  let c = expr_of (loc_in two.locs) (VCap c1) in
  List.iter
    (fun (name, act, args) ->
      let bs = symb_run two act args in
      List.iter
        (fun (kind, fact) ->
          check
            (Fmt.str "%s, a path for %s" name kind)
            (List.exists
               (fun b ->
                 Monadic.FOSolver.check_entailment ~pc:(Monadic.Branch.pc b)
                   fact)
               bs))
        [
          ("NULL", Symb.CheriActions.is_null x);
          ("a capability", Expr.list_length x == i 10);
        ])
    [
      ("load, unknown address", load, [ x; int32 ]);
      ("store, unknown address", store, [ x; seven; int32 ]);
      ("move, unknown source", move, [ c; x; i 16 ]);
      ("move, unknown destination", move, [ x; c; i 16 ]);
      ("free, unknown address", free, [ x ]);
      ("store of an unknown value", store, [ c; x; Expr.string "cap16" ]);
    ]

let () = finish "layers"
