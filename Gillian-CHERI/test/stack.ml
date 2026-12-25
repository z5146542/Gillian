(* The whole stack: programs as lists of calls, each with its answer, as the
   Rocq has them (bot_theories/Stacks/Cheri/CheriChecks.v), under their names, on
   both halves. A block is named by the order of its allocation, and a call after
   an error runs from the memory that the error left.

   Each script runs on both symbolic stacks, the one with the blocks' permission
   level and the one without it, and has the same answers. One that lowers a
   level runs on the first alone.

   Left out, with the reason:
   - [bit_out_of_place]: in tags.ml, with the block's own checks;
   - [a_run_of_the_stack], [one_function], [kept_is_held], [forged_is_not_held],
     [shifted_in_cleared], [global_let_in], [fifteen_let_in], [not_let_in],
     [two_broken_unheld], [one_over_alone], [half_moved_unheld],
     [zeroed_unheld], [freed_unheld]: they are about the relation, or say of a
     state what no answer tells. Their scripts run here as far as answers go;
   - CheriStackChecks.v [no_level_no_step]: the concrete half always has the
     level;
   - CheriStackChecks.v [modes], and CheriSymbolicBlockChecks.v
     [exact_gives_up]: they say which modes a stack of the Rocq has, and what
     the block does in one that is both. *)

open Cse_concrete.Val
open Both
open Conc.CapValue

let z = Z.of_int
let int n = VInt (z n)
let u8 = "int8unsigned"
let i8 = "int8signed"

(* {1 Calls and answers} *)

let is v = Answers [ v ]
let done_ = Answers []
let undef = is VNull
let error err = Refused err

let at_block b outs =
  Failed_below (VString "map-lookup err: sub" :: VLoc b :: outs)

let after_free b = at_block b [ VString "free sub: use after free" ]
let alloc n r = (Layer (Checked Checked_alloc), [ int n ], r)
let load a ch r = (Layer (Checked Checked_load), [ a; VString ch ], r)
let store a v ch r = (Layer (Checked Checked_store), [ a; v; VString ch ], r)
let free a r = (Layer Checked_free, [ a ], r)
let move d s n r = (Layer (Checked Checked_move), [ d; s; int n ], r)
let store_zeros a n r = (Layer (Checked Checked_store_zeros), [ a; int n ], r)
let new_cap b n = Conc.CheriAuthorise.new_cap b Z.zero (z n)

(* the first three allocations, of 32 bytes each *)
let c1 = new_cap "1" 32
let c2 = new_cap "2" 32
let c3 = new_cap "3" 32
let ca o c = VCap (set_addr (z o) c)
let un c = VCap (untag c)
let lacks = clear_perm
let two32 = [ alloc 32 (is (VCap c1)); alloc 32 (is (VCap c2)) ]
let three32 = two32 @ [ alloc 32 (is (VCap c3)) ]

let plays_level name script =
  ignore (Level.play (name ^ ", with the level") Level.empty script)

let plays name script =
  ignore (play name empty script : state);
  plays_level name script

(* [c2] is kept at the start of the first block *)
let kept = three32 @ [ store (VCap c1) (VCap c2) "cap16" done_ ]

(* {1 The errors of a load and of a store} *)

let () =
  plays "load_errors"
    [
      alloc 32 (is (VCap c1));
      store (ca 28 c1) (int 7) "int32" done_;
      load (ca 28 c1) "int32" (is (int 7));
      load (VPtr ("1", z 28)) "int32" (error "Type");
      load (ca 28 c1) "int128" (error "Type");
      load (int 0) "int32" (error "TagViolation");
      load (ca 28 (untag c1)) "int32" (error "TagViolation");
      load (ca 28 (lacks CPLoad c1)) "int32" (error "PermitLoadViolation");
      load (ca 32 c1) "int32" (error "LengthViolation");
      load (ca (-4) c1) "int32" (error "LengthViolation");
      load (ca 8 c1) "cap16" (error "BadAddressViolation");
      free (VCap c1) (is (un c1));
      load (ca 28 c1) "int32" (after_free "1");
    ];
  plays "store_errors"
    (two32
    @ [
        store (VPtr ("1", Z.zero)) (int 7) "int32" (error "Type");
        store (VCap c1) (VCap c2) "int32" (error "Type");
        store (VCap c1) (int 7) "cap16" (error "Type");
        store (int 0) (int 7) "int32" (error "TagViolation");
        store (un c1) (int 7) "int32" (error "TagViolation");
        store
          (VCap (lacks CPStore c1))
          (int 7) "int32"
          (error "PermitStoreViolation");
        store (ca 32 c1) (int 7) "int32" (error "LengthViolation");
        store (ca 8 c1) (VCap c2) "cap16" (error "BadAddressViolation");
        load (VCap c1) "int32" undef;
      ]);
  let no_cap = VCap (lacks CPCapStore c1) in
  let no_local = VCap (lacks CPCapStoreLocal c1) in
  let local = lacks CPGlobal c2 in
  plays "store_cap_permissions"
    (two32
    @ [
        store no_cap (VCap c2) "cap16" (error "PermitStoreCapViolation");
        load (VCap c1) "cap16" undef;
        store no_cap (un c2) "cap16" done_;
        load (VCap c1) "cap16" (is (un c2));
        store no_local (VCap local) "cap16"
          (error "PermitStoreLocalCapViolation");
        load (VCap c1) "cap16" (is (un c2));
        store no_local (VCap c2) "cap16" done_;
        load (VCap c1) "cap16" (is (VCap c2));
        store (VCap c1) (VCap local) "cap16" done_;
        load (VCap c1) "cap16" (is (VCap local));
      ])

(* {1 Any place for a plain value} *)

let () =
  plays "misaligned_plain"
    (two32
    @ [
        store (ca 26 c1) (int 7) "int32" done_;
        load (ca 26 c1) "int32" (is (int 7));
        load (ca 30 c1) "int32" (error "LengthViolation");
        store (ca 3 c1) (int (-2)) "int64" done_;
        load (ca 3 c1) "int64" (is (int (-2)));
        store (ca 26 c1) (VCap c2) "cap16" (error "LengthViolation");
        store (ca 8 c1) (VCap c2) "cap16" (error "BadAddressViolation");
        store (ca 8 c1) (int 0) "cap16" (error "BadAddressViolation");
        load (ca 8 c1) "cap16" (error "BadAddressViolation");
        load (ca 26 c1) "int32" (is (int 7));
      ]);
  plays "misaligned_no_block"
    (two32
    @ [
        free (VCap c1) (is (un c1));
        load (ca 26 c1) "int32" (after_free "1");
        store (ca 26 c1) (int 7) "int32" (after_free "1");
      ]);
  plays "misaligned_no_block, absent"
    [ load (ca 26 c1) "int32" Missed; store (ca 26 c1) (int 7) "int32" Missed ];
  plays "misaligned_across"
    (two32
    @ [
        store (VCap c1) (int 0x04030201) "int32" done_;
        store (ca 4 c1) (int 0x08070605) "int32" done_;
        load (ca 2 c1) "int32" (is (int 0x06050403));
        store (ca 2 c1) (int 0x09090909) "int32" done_;
        load (ca 2 c1) "int32" (is (int 0x09090909));
        load (VCap c1) "int32" (is (int 0x09090201));
        load (ca 4 c1) "int32" (is (int 0x08070909));
      ])

(* {1 A capability in memory} *)

let two_broken =
  kept
  @ [
      store (ca 16 c1) (VCap c3) "cap16" done_;
      store (ca 14 c1) (int 7) "int32" done_;
    ]

(* A copy byte by byte, from offset 0 to 16. The bytes that are written are
   those of [written]. *)
let by_bytes ch written =
  kept
  @ List.concat
      (List.init 16 (fun i ->
           [
             load (ca i c1) ch (is (fragment (z i) (untag c2)));
             store (ca (16 + i) c1) (fragment (z i) written) ch done_;
           ]))
  @ [
      load (ca 16 c1) "cap16" (is (un c2));
      load (VCap c1) "cap16" (is (VCap c2));
    ]

let () =
  plays "loaded_and_used"
    (kept
    @ [
        load (VCap c1) "cap16" (is (VCap c2));
        store (ca 4 c2) (int 5) "int32" done_;
        load (ca 4 c2) "int32" (is (int 5));
        load (VCap (lacks CPCapLoad c1)) "cap16" (is (un c2));
        load (ca 4 (untag c2)) "int32" (error "TagViolation");
        load (VCap c1) "cap16" (is (VCap c2));
      ]);
  plays "overwritten"
    (kept
    @ [
        store (ca 16 c1) (int 1) u8 done_;
        load (VCap c1) "cap16" (is (VCap c2));
        store (ca 4 c1) (int 1) u8 done_;
        load (VCap c1) "cap16" undef;
        load (ca 4 c1) u8 (is (int 1));
        load (ca 5 c1) u8 (is (fragment (z 5) (untag c2)));
      ]);
  plays "read_as_integer"
    (kept
    @ [
        load (ca 4 c1) "int32" undef;
        load (ca 2 c1) "int32" undef;
        load (ca 14 c1) "int32" undef;
        load (VCap c1) "cap16" (is (VCap c2));
      ]);
  plays "misaligned_over_capabilities"
    (two_broken
    @ [
        load (ca 14 c1) "int32" (is (int 7));
        load (VCap c1) "cap16" undef;
        load (ca 16 c1) "cap16" undef;
        load (ca 13 c1) u8 (is (fragment (z 13) (untag c2)));
        load (ca 18 c1) u8 (is (fragment (z 2) (untag c3)));
      ]);
  plays "copied_by_bytes" (by_bytes u8 (untag c2));
  plays "copied_by_bytes, signed" (by_bytes i8 (untag c2));
  plays "forged_by_bytes" (by_bytes u8 c2);
  plays "forged_by_bytes, signed" (by_bytes i8 c2);
  plays "one_byte_back"
    (kept
    @ [
        store (ca 5 c1) (fragment (z 5) (untag c2)) u8 done_;
        load (VCap c1) "cap16" (is (un c2));
      ]);
  plays "null_pointer"
    (two32
    @ [
        load (VCap c1) "cap16" undef;
        store (VCap c1) (int 0) "cap16" done_;
        load (VCap c1) "cap16" (is (int 0));
        load (VCap c1) "int32" (is (int 0));
        load (int 0) "int32" (error "TagViolation");
        store (ca 3 c1) (int 1) u8 done_;
        load (VCap c1) "cap16" undef;
      ]);
  (* the scripts of [one_over_alone] and [forged_is_not_held], and what loads
     answer after them *)
  plays "one_over"
    (kept
    @ [
        store (VCap c1) (VCap c3) "cap16" done_;
        load (VCap c1) "cap16" (is (VCap c3));
      ]);
  plays "forged"
    (two32
    @ List.init 16 (fun i -> store (ca i c1) (fragment (z i) c2) u8 done_)
    @ [ load (VCap c1) "cap16" (is (un c2)) ])

(* {1 The moves} *)

(* The refusal of a store at [o] of the block [b], of [n] bytes. *)
let refused b o n name =
  let at = [ VString "move: store"; VLoc b; VNat (z o); VNat (z n) ] in
  Failed_below (at @ [ VString name ])

(* Other bytes moved over its first half leave the other half, one fragment at
   each place, and it is undefined. Its own first half moved back makes it whole
   and untagged. Moved back in one window, it has its tag. *)
let half_moved =
  kept
  @ [
      move (ca 16 c3) (VCap c1) 16 done_;
      store (VCap c3) (int 5) "int64" done_;
      move (VCap c1) (VCap c3) 8 done_;
    ]

let half_lost =
  half_moved
  @ [
      load (VCap c1) "int64" (is (int 5));
      load (ca 8 c1) u8 (is (fragment (z 8) (untag c2)));
      load (VCap c1) "cap16" undef;
    ]

let () =
  plays "there_and_back"
    (kept
    @ [
        move (VCap c3) (VCap c1) 32 done_;
        load (VCap c3) "cap16" (is (VCap c2));
        load (ca 16 c3) "cap16" undef;
        move (ca 16 c1) (VCap c3) 16 done_;
        load (ca 16 c1) "cap16" (is (VCap c2));
      ]);
  (* a capability that lands where none may lie loses its tag for good, *)
  plays "shifted_and_back"
    (kept
    @ [
        move (ca 8 c3) (VCap c1) 16 done_;
        load (ca 8 c3) "cap16" (error "BadAddressViolation");
        move (ca 16 c1) (ca 8 c3) 16 done_;
        load (ca 16 c1) "cap16" (is (un c2));
        load (VCap c1) "cap16" (is (VCap c2));
      ]);
  (* and so does one that no single move holds whole *)
  plays "in_two_halves"
    (kept
    @ [
        move (VCap c3) (VCap c1) 8 done_;
        load (VCap c3) "cap16" undef;
        move (ca 8 c3) (ca 8 c1) 8 done_;
        load (VCap c3) "cap16" (is (un c2));
      ]);
  plays "half_restored"
    (half_lost
    @ [ move (VCap c1) (ca 16 c3) 8 done_; load (VCap c1) "cap16" (is (un c2)) ]
    );
  plays "whole_restored"
    (half_lost
    @ [
        move (VCap c1) (ca 16 c3) 16 done_;
        load (VCap c1) "cap16" (is (VCap c2));
      ]);
  let c = new_cap "1" 48 in
  plays "overlapping"
    [
      alloc 48 (is (VCap c));
      store (VCap c) (ca 1 c) "cap16" done_;
      store (ca 16 c) (ca 2 c) "cap16" done_;
      move (ca 16 c) (VCap c) 32 done_;
      load (ca 16 c) "cap16" (is (ca 1 c));
      load (ca 32 c) "cap16" (is (ca 2 c));
      move (VCap c) (ca 16 c) 32 done_;
      load (VCap c) "cap16" (is (ca 1 c));
      load (ca 16 c) "cap16" (is (ca 2 c));
    ];
  plays "move_errors"
    (two32
    @ [
        move (int 0) (int 0) 0 done_;
        move (int 0) (VCap c1) 1 (error "TagViolation");
        move (VCap c2) (VCap (lacks CPLoad c1)) 4 (error "PermitLoadViolation");
        move
          (VCap (lacks CPStore c2))
          (VCap c1) 4
          (error "PermitStoreViolation");
        move (VCap c2) (ca 1 c1) 32 (error "LengthViolation");
        move (ca 1 c2) (VCap c1) 32 (error "LengthViolation");
        move (ca 1 c2) (ca 3 c1) 5 done_;
        load (ca 1 c2) u8 undef;
      ])

(* {2 The permissions choose the move}

   Each script has windows on which its move and another one differ. *)

let no_store = lacks CPCapStore c3
let no_local = lacks CPCapStoreLocal c3
let local = lacks CPGlobal c2

let () =
  let no_cap_load = VCap (lacks CPCapLoad c1) in
  plays "move_without_cap_load"
    (kept
    @ [
        move (VCap c3) (VCap c1) 32 done_;
        load (VCap c3) "cap16" (is (VCap c2));
        move (VCap c3) no_cap_load 32 done_;
        load (VCap c3) "cap16" (is (un c2));
        load (VCap c1) "cap16" (is (VCap c2));
      ]);
  plays "move_without_cap_store"
    (kept
    @ [
        move (VCap no_store) (VCap c1) 32
          (refused "3" 0 32 "PermitStoreCapViolation");
        load (VCap c3) "cap16" undef;
        move (VCap no_store) (ca 16 c1) 16 done_;
        move (ca 8 no_store) (VCap c1) 16 done_;
        load (ca 8 c3) u8 (is (fragment (z 0) (untag c2)));
        move (VCap no_store) no_cap_load 16 done_;
        load (VCap c3) "cap16" (is (un c2));
      ]);
  let kept_local = store (ca 16 c1) (VCap local) "cap16" done_ in
  plays "move_without_cap_store_local"
    (kept
    @ [
        kept_local;
        move (VCap no_local) (VCap c1) 32
          (refused "3" 0 32 "PermitStoreLocalCapViolation");
        load (VCap c3) "cap16" undef;
        move (VCap no_local) (VCap c1) 16 done_;
        load (VCap c3) "cap16" (is (VCap c2));
        move (VCap no_local) (VCap c1) 24 done_;
        load (ca 16 c3) u8 (is (fragment (z 0) (untag local)));
      ]);
  (* a byte's own bit, which only a load below the tags answers *)
  let bit c o v = (Tagged Load, [ VPtr (c, z o); VString u8 ], is v) in
  let bit_below c o v = (Below Load, [ VPtr (c, z o); VString u8 ], is v) in
  plays "shifted_in"
    (kept
    @ [ move (ca 8 no_store) (VCap c1) 16 done_ ]
    @ List.init 16 (fun i -> bit_below "3" (8 + i) (fragment (z i) (untag c2)))
    );
  plays "global_let_in"
    (kept
    @ [
        move (VCap no_local) (VCap c1) 32 done_;
        load (VCap c3) "cap16" (is (VCap c2));
      ]);
  (* A local capability that has lost a byte is let in, with the fifteen others'
     bits on, and none is held there. *)
  plays "fifteen_let_in"
    (kept
    @ [
        kept_local;
        store (ca 16 c1) (int 5) u8 done_;
        move (VCap no_local) (VCap c1) 32 done_;
        load (ca 16 c3) "cap16" undef;
        bit "3" 17 (fragment (z 1) (untag local));
      ]
    @ List.init 15 (fun i ->
          bit_below "3" (17 + i) (fragment (z (i + 1)) local)));
  (* after a refusal the memory is as before *)
  let not_let_in name script d error =
    let before = play name empty script in
    let after =
      play name before [ move (VCap d) (VCap c1) 16 (refused "3" 0 16 error) ]
    in
    let shown st = Fmt.str "%a" Conc_stack.pp st.conc in
    check (name ^ ", the memory") (String.equal (shown before) (shown after))
  in
  not_let_in "not_let_in" kept no_store "PermitStoreCapViolation";
  not_let_in "not_let_in, local"
    (three32 @ [ store (VCap c1) (VCap local) "cap16" done_ ])
    no_local "PermitStoreLocalCapViolation"

(* {1 [free]} *)

let () =
  plays "free_rules"
    (two32
    @ [
        free (int 0) (is (int 0));
        free (un c1) (error "TagViolation");
        free (ca 4 c1) (error "logical");
        free (VCap (set_bounds (z 16) c1)) (error "logical");
        free (VCap c1) (is (un c1));
        free (VCap c1) (error "after");
        free (un c1) (error "TagViolation");
        store (VCap c2) (int 1) "int32" done_;
        load (VCap c2) "int32" (is (int 1));
        alloc 0 (is (VCap (new_cap "3" 0)));
        free (VCap (new_cap "3" 0)) (is (un (new_cap "3" 0)));
      ]);
  plays "freed_behind"
    (kept
    @ [
        free (VCap c2) (is (un c2));
        load (VCap c1) "cap16" (is (VCap c2));
        load (VCap c2) "int32" (after_free "2");
        free (VCap c2) (error "after");
      ])

(* {1 Programs that end in a violation} *)

let () =
  let x = new_cap "1" 12 in
  plays "buffer_overflow"
    [
      alloc 12 (is (VCap x));
      store (ca 0 x) (int 0) "int32" done_;
      store (ca 4 x) (int 1) "int32" done_;
      store (ca 8 x) (int 2) "int32" done_;
      store (ca 12 x) (int 3) "int32" (error "LengthViolation");
      load (ca 8 x) "int32" (is (int 2));
    ];
  plays "dangling_pointer"
    [
      alloc 32 (is (VCap c1));
      store (VCap c1) (int 7) "int32" done_;
      load (VCap c1) "int32" (is (int 7));
      free (VCap c1) (is (un c1));
      load (VCap c1) "int32" (after_free "1");
    ];
  plays "double_free"
    [
      alloc 32 (is (VCap c1));
      free (VCap c1) (is (un c1));
      free (un c1) (error "TagViolation");
    ];
  plays "invalid_free"
    [
      alloc 32 (is (VCap c1));
      free (ca 1 c1) (error "logical");
      free (ca 0 c1) (is (un c1));
    ]

(* {1 A global object} *)

(* what the code before main does, but for the level *)
let variable =
  [ alloc 32 (is (VCap c1)); store (ca 4 c1) (int 7) "int32" done_ ]

let lower b level r = (Below Drop, [ VPtr (b, Z.zero); VNat (z level) ], r)
let below_level b why = at_block b [ VString why ]

let () =
  plays_level "global_variable"
    (variable
    @ [
        lower "1" 2 done_;
        store (ca 8 c1) (int 8) "int32" done_;
        load (ca 4 c1) "int32" (is (int 7));
        load (ca 8 c1) "int32" (is (int 8));
        free (VCap c1) (below_level "1" "free err: perm");
        load (ca 4 c1) "int32" (is (int 7));
      ]);
  (* with its level left as it is, the block is freed *)
  plays "heap_variable"
    (variable
    @ [
        store (ca 8 c1) (int 8) "int32" done_;
        free (VCap c1) (is (un c1));
        load (ca 4 c1) "int32" (after_free "1");
      ]);
  let constant = lacks CPStore c1 in
  plays_level "global_constant"
    (variable
    @ [
        lower "1" 2 done_;
        load (ca 4 constant) "int32" (is (int 7));
        store (ca 4 constant) (int 8) "int32" (error "PermitStoreViolation");
        free (VCap constant) (below_level "1" "free err: perm");
        load (ca 4 constant) "int32" (is (int 7));
      ]);
  (* a level is lowered once, and a capability in the object goes through *)
  plays_level "global_twice"
    (variable
    @ [
        store (ca 16 c1) (VCap c1) "cap16" done_;
        lower "1" 2 done_;
        lower "1" 2
          (at_block "1" [ VString "free sub: err"; VString "perm: too low" ]);
        load (ca 16 c1) "cap16" (is (VCap c1));
      ]);
  (* the level answers before the refusal of a move's destination does *)
  let into_level level r =
    plays_level
      (Fmt.str "a refused move into a block at level %d" level)
      (two32
      @ [
          store (VCap c1) (VCap c2) "cap16" done_;
          lower "2" level done_;
          move (VCap (lacks CPCapStore c2)) (VCap c1) 16 r;
        ])
  in
  into_level 2 (refused "2" 0 16 "PermitStoreCapViolation");
  into_level 1
    (Failed_below [ VString "move: store"; VLoc "2"; VNat Z.zero; VNat (z 16) ])

(* The two actions that set a global up, called as the runtime calls them. A
   block of zeros at a named location answers as one from [alloc] with a zero
   stored in each byte. *)
let () =
  let open Gil_syntax in
  let module S = Symb.CheriStack in
  let loc = Expr.Lit (Loc (key "1")) in
  let concrete mem name args =
    Cheri_gil_lib.CMemory.execute_action name mem args
  in
  let symbolic pc symb name args =
    let a = Option.get (Level.Symb_stack.action_from_str name) in
    Monadic.Delayed.resolve ~curr_pc:pc
      (Level.Symb_stack.execute_action a symb args)
  in
  let made n =
    let conc =
      match
        concrete Level.empty.conc "allocglobal" [ Loc (key "1"); Int (z n) ]
      with
      | Ok (mem, []) -> mem
      | _ -> Fmt.failwith "allocglobal, concrete"
    in
    match
      symbolic Level.empty.pc Level.empty.symb "allocglobal" [ loc; Expr.int n ]
    with
    | [ b ] -> (
        match Monadic.Branch.value b with
        | Ok (symb, []) ->
            { Level.conc; symb; pc = Monadic.Branch.pc b; locs = [ loc ] }
        | _ -> Fmt.failwith "allocglobal, symbolic")
    | _ -> Fmt.failwith "allocglobal: more than one path"
  in
  let reads =
    let zero = is (int 0) in
    List.concat_map
      (fun (ch, width) ->
        List.init (33 - width) (fun o -> load (ca o c1) ch zero))
      [ (u8, 1); (i8, 1); ("int16signed", 2); ("int32", 4); ("int64", 8) ]
    @ [ load (ca 0 c1) "cap16" zero; load (ca 16 c1) "cap16" zero ]
  in
  let global = made 32 in
  ignore (Level.play "zeros, of a global" global reads);
  plays "zeros, stored"
    (alloc 32 (is (VCap c1))
     :: List.init 32 (fun o -> store (ca o c1) (int 0) u8 done_)
    @ reads);
  let none = VCap (new_cap "1" 0) in
  let uses =
    [
      load none u8 (error "LengthViolation");
      load none "cap16" (error "LengthViolation");
      move none none 0 done_;
      lower "1" 2 done_;
      free none (below_level "1" "free err: perm");
    ]
  in
  ignore (Level.play "no bytes, of a global" (made 0) uses);
  plays_level "no bytes, allocated" (alloc 0 (is none) :: uses);
  (* and it is the block that [alloc] makes ([cmm_init_int_zero],
     [BlockTree.v]) *)
  let entry conc = Conc.CheriMemory.ShapedMemory.Map.get_entry (key "1") conc in
  let allocated, _ =
    Level.conc_step Level.empty (Layer (Checked Checked_alloc)) [ VInt Z.zero ]
  in
  check "no bytes, the same block" (entry (made 0).conc = entry allocated);
  let fails r = r <> [] && List.for_all Result.is_error r in
  let values bs = List.map Monadic.Branch.value bs in
  check "a held location, concrete"
    (Result.is_error
       (concrete global.conc "allocglobal" [ Loc (key "1"); Int (z 8) ]));
  check "a held location, symbolic"
    (fails
       (values
          (symbolic global.pc global.symb "allocglobal" [ loc; Expr.int 8 ])));
  check "the level by the runtime's call, concrete"
    (match concrete global.conc "dropperm" [ Loc (key "1"); Int (z 2) ] with
    | Ok (mem, []) ->
        fst
          (Level.conc_step global (Below Drop)
             [ VPtr ("1", Z.zero); VNat (z 2) ])
        = mem
    | _ -> false);
  check "the level by the runtime's call, symbolic"
    (match
       values (symbolic global.pc global.symb "dropperm" [ loc; Expr.int 2 ])
     with
    | [ Ok (symb, []) ] ->
        fails (values (symbolic global.pc symb "dropperm" [ loc; Expr.int 2 ]))
    | _ -> false);
  (* [no_level_gives_up], and for a block at a location the same *)
  List.iter
    (fun (name, args) ->
      let a = Option.get (S.No_level.action_from_str name) in
      check
        (name ^ ", without the level")
        (match
           values
             (Monadic.Delayed.resolve ~curr_pc:(pc_of [])
                (S.No_level.execute_action a (S.No_level.empty ()) args))
         with
        | [ Error (Abort why) ] ->
            why = "a global object, and the init data names none"
        | _ -> false))
    [ ("allocglobal", [ loc; Expr.int 8 ]); ("dropperm", [ loc; Expr.int 2 ]) ]

(* {1 A block held in part} *)

let () =
  let from name script =
    ignore (play name half script : state);
    ignore (Level.play (name ^ ", with the level") Level.half script)
  in
  from "held_in_part"
    [
      load (ca 8 c1) "int32" undef;
      load (ca 16 c1) "int32" Missed;
      load (ca 16 c1) "cap16" Missed;
      store (ca 16 c1) (int 1) "int32" Missed;
      free (VCap c1) Missed;
      store (ca 8 c1) (int 1) "int32" done_;
      load (ca 8 c1) "int32" (is (int 1));
    ];
  (* what a miss of the concrete half tells *)
  let told name act args expected =
    let _, outs = conc_outs half act args in
    check ("held_in_part, told, " ^ name) (List.equal equal outs expected)
  in
  let missing what n ch =
    [
      VString "map-lookup miss: sub";
      VLoc "1";
      VString "free sub: miss";
      VString "miss";
      VString "cell";
      VString what;
      VNat (z n);
      VString ch;
    ]
  in
  let checked a = Layer (Checked a) in
  told "load" (checked Checked_load)
    [ ca 16 c1; VString "cap16" ]
    (missing "load" 16 "cap16");
  told "store" (checked Checked_store)
    [ ca 16 c1; int 1; VString "int32" ]
    (missing "store" 16 "int32");
  told "free" (Layer Checked_free) [ VCap c1 ]
    [
      VString "map-lookup miss: sub";
      VLoc "1";
      VString "free err: miss";
      VString "cells";
      VNat (z 16);
      VNat (z 32);
    ];
  plays "held_whole"
    [
      alloc 32 (is (VCap c1));
      load (ca 8 c1) "int32" undef;
      load (ca 16 c1) "int32" undef;
      load (ca 16 c1) "cap16" undef;
      store (ca 16 c1) (int 1) "int32" done_;
      free (VCap c1) (is (un c1));
    ]

(* {1 The store of zeros} *)

(* what the block "1" answers where its store of zeros fails: the half of the
   move that fails, the window, and the reason *)
let zeros_place side o n words =
  VString side :: VLoc "1" :: VNat (z o) :: VNat (z n) :: words

let zeros_fail side o n = Failed_below (zeros_place side o n [])

(* a capability of the first block with bounds past its end *)
let wide = new_cap "1" 64

let () =
  let from name st level_st script =
    ignore (play name st script : state);
    ignore (Level.play (name ^ ", with the level") level_st script)
  in
  (* what a miss of the concrete half tells *)
  let told name conc a n words =
    let _, outs =
      conc_outs { empty with conc } (Layer (Checked Checked_store_zeros))
        [ a; int n ]
    in
    check (name ^ ", told") (List.equal equal outs words)
  in
  let c = new_cap "1" 4096 in
  let one_leaf =
    [ alloc 4096 (is (VCap c)); store_zeros (VCap c) 4096 done_ ]
  in
  plays "zeros_one_leaf" one_leaf;
  (let module M = Conc.CheriMemory in
  let st = play "zeros_one_leaf, the leaf" empty one_leaf in
  let whole = z 4096 in
  check "zeros_one_leaf, the concrete memory"
    (M.ShapedMemory.Map.get_entry (key "1") st.conc
    = SL
        ( Some 3,
          ( Some (Leaf (Owned (Compact (UZeros, whole)), Z.zero, whole)),
            Some whole ) ));
  check "zeros_one_leaf, the symbolic memory"
    (List.mem "zeros"
       (List.map
          (fun (p, _, _) -> Symb_stack.pred_to_str p)
          (Symb_stack.assertions st.symb))
    && List.length (Symb_stack.assertions st.symb) = 2));
  plays "zeros_loaded_back"
    (kept
    @ [
        store_zeros (VCap c1) 32 done_;
        load (VCap c1) "cap16" (is (int 0));
        load (ca 16 c1) "cap16" (is (int 0));
        load (ca 4 c1) "int32" (is (int 0));
        load (ca 3 c1) "int64" (is (int 0));
        load (ca 31 c1) u8 (is (int 0));
        store (ca 16 c1) (VCap c2) "cap16" done_;
        load (ca 16 c1) "cap16" (is (VCap c2));
        load (VCap c1) "cap16" (is (int 0));
      ]);
  (* the script of [zeroed_unheld] too *)
  plays "zeros_inside"
    (kept
    @ [
        store_zeros (ca 5 c1) 3 done_;
        load (ca 4 c1) u8 (is (fragment (z 4) (untag c2)));
        load (ca 5 c1) u8 (is (int 0));
        load (ca 8 c1) u8 (is (fragment (z 8) (untag c2)));
        load (VCap c1) "cap16" undef;
      ]);
  plays "zeros_without_cap_store"
    (kept
    @ [
        store_zeros
          (VCap (lacks CPCapStoreLocal (lacks CPCapStore c1)))
          32 done_;
        load (VCap c1) "cap16" (is (int 0));
      ]);
  let ill_shaped args =
    (Layer (Checked Checked_store_zeros), args, error "Type")
  in
  plays "zeros_errors"
    (two32
    @ [
        ill_shaped [ VCap c1 ];
        ill_shaped [ VCap c1; int 1; int 1 ];
        ill_shaped [ VCap c1; VNat (z 4) ];
        store_zeros (int 0) (-1) (error "Type");
        store_zeros (int 0) 0 done_;
        store_zeros (ca 100 (untag c1)) 0 done_;
        store_zeros (VPtr ("1", Z.zero)) 4 (error "Type");
        store_zeros (int 7) 4 (error "Type");
        store_zeros (int 0) 4 (error "TagViolation");
        store_zeros (un (lacks CPStore c1)) 4 (error "TagViolation");
        store_zeros (VCap (lacks CPStore c1)) 33 (error "PermitStoreViolation");
        store_zeros (VCap c1) 33 (error "LengthViolation");
        store_zeros (ca (-1) c1) 4 (error "LengthViolation");
        load (VCap c1) "cap16" undef;
      ]);
  plays "zeros_no_block"
    [ store_zeros (ca 4 c1) 8 Missed; store_zeros (ca 4 c1) 0 done_ ];
  told "zeros_no_block" empty.conc (ca 4 c1) 8
    (zeros_place "move: load" 4 8 [ VString "miss"; VString "block" ]);
  plays "zeros_after_free"
    (two32
    @ [
        free (VCap c1) (is (un c1));
        store_zeros (ca 4 c1) 8 (zeros_fail "move: load" 4 8);
        store_zeros (ca 4 c1) 0 done_;
      ]);
  plays "zeros_past_the_end"
    (two32
    @ [
        store_zeros (ca 28 wide) 8 (zeros_fail "move: store" 28 8);
        load (ca 28 c1) "int32" undef;
        store_zeros (ca 40 wide) 0 done_;
      ]);
  plays_level "zeros_level, 2"
    (two32
    @ [
        lower "1" 2 done_;
        store_zeros (ca 4 c1) 8 done_;
        load (ca 4 c1) "int64" (is (int 0));
      ]);
  plays_level "zeros_level, 1"
    (two32
    @ [
        lower "1" 1 done_;
        store_zeros (ca 4 c1) 8 (zeros_fail "move: store" 4 8);
        store_zeros (ca 4 c1) 0 done_;
      ]);
  from "zeros_held_in_part" half Level.half
    [
      store_zeros (ca 8 c1) 8 done_;
      load (ca 8 c1) "int64" (is (int 0));
      store_zeros (ca 12 c1) 8 Missed;
      store_zeros (ca 28 wide) 8 (zeros_fail "move: store" 28 8);
      store_zeros (ca 16 c1) 0 done_;
    ];
  told "zeros_held_in_part" half.conc (ca 12 c1) 8
    (zeros_place "move: store" 12 8 [ VString "miss"; VString "cell" ]);
  let no_level = Level.part ~level:false 32 in
  ignore
    (Level.play "zeros_no_level" no_level
       [ store_zeros (ca 4 c1) 8 Missed; store_zeros (ca 4 c1) 0 done_ ]);
  told "zeros_no_level" no_level.conc (ca 4 c1) 8
    (zeros_place "move: store" 4 8 [ VString "perm: miss"; VNat (z 2) ])

(* The store of zeros and a loop that stores the byte 0 at each place of the
   window leave the same: every load of the block, at every chunk, answers alike
   after one and after the other, on both halves. *)
let () =
  let chunks =
    [
      (u8, 1);
      (i8, 1);
      ("int16signed", 2);
      ("int16unsigned", 2);
      ("int32", 4);
      ("int64", 8);
      ("cap16", 16);
    ]
  in
  let before = kept @ [ store (ca 20 c1) (int (-2)) "int64" done_ ] in
  let reads =
    List.concat_map
      (fun (ch, width) ->
        List.init (33 - width) (fun o ->
            (Layer (Checked Checked_load), [ ca o c1; VString ch ])))
      chunks
  in
  let window (o, n) =
    let one = before @ [ store_zeros (ca o c1) n done_ ] in
    let loop =
      before @ List.init n (fun i -> store (ca (o + i) c1) (int 0) u8 done_)
    in
    let name = Fmt.str "zeros from %d, %d bytes" o n in
    let st = play (name ^ ", by bytes") empty loop in
    let answers =
      List.map (fun (a, vs) -> (a, vs, snd (conc_step st a vs))) reads
    in
    ignore (play (name ^ ", by bytes, read") st answers : state);
    plays (name ^ ", at once, read") (one @ answers)
  in
  List.iter window
    [ (0, 32); (0, 16); (16, 16); (5, 3); (8, 16); (15, 2); (31, 1); (3, 0) ]

(* {1 The stack of a run}

   Under verify every program keeps the level; under wpst and exec one that names a
   global object does. *)

let () =
  let open Stacks.Choice in
  let genv symbols = String_map.of_seq (List.to_seq symbols) in
  let procedure = ("f", Global_env.FunDef "f") in
  let none = genv [ procedure ] in
  let global = genv [ procedure; ("g", Global_env.GlobVar "g") ] in
  let stack mode genv =
    Cheri_gil_lib.MonadicSMemory.Init_data.stack_for mode genv
  in
  List.iter
    (fun (mode, without) ->
      let name = Gillian.Utils.Exec_mode.to_string mode in
      check (name ^ ", no global object") (stack mode none = without);
      check (name ^ ", a global object") (stack mode global = Level))
    Gillian.Utils.Exec_mode.
      [ (Verification, Level); (Symbolic, No_level); (Concrete, No_level) ]

let () = finish "stack"
