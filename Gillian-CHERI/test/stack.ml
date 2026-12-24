(* The whole stack: programs as lists of calls, each with its answer, as the
   Rocq has them (bot_theories/Stacks/Cheri/CheriChecks.v), under their names, on
   both halves. A block is named by the order of its allocation, and a call after
   an error runs from the memory that the error left.

   Left out, with the reason:
   - [global_variable], [global_constant]: they lower the level of a block, and
     the memory here has no level that a program can lower;
   - [bit_out_of_place]: in tags.ml, with the block's own checks;
   - [a_run_of_the_stack], [one_function], [kept_is_held], [forged_is_not_held],
     [shifted_in_cleared], [global_let_in], [fifteen_let_in], [not_let_in],
     [two_broken_unheld], [one_over_alone], [half_moved_unheld],
     [freed_unheld]: they are about the relation, or say of a state what no
     answer tells. Their scripts run here as far as answers go;
   - CheriStackChecks.v [no_level_no_step], [no_level_gives_up], [modes], and
     CheriSymbolicBlockChecks.v [exact_gives_up]: the action that lowers a level
     is no action of this instance, and the others say which modes a stack of
     the Rocq has, or what the block does in one that is both. *)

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
let plays name script = ignore (play name empty script : state)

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
    ];
  plays "heap_variable"
    [
      alloc 32 (is (VCap c1));
      store (ca 4 c1) (int 7) "int32" done_;
      store (ca 8 c1) (int 8) "int32" done_;
      free (VCap c1) (is (un c1));
      load (ca 4 c1) "int32" (after_free "1");
    ]

(* {1 A block held in part} *)

let () =
  let from name st script = ignore (play name st script : state) in
  from "held_in_part" half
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
  from "held_whole"
    (play "held_whole 0" empty [ alloc 32 (is (VCap c1)) ])
    [
      load (ca 8 c1) "int32" undef;
      load (ca 16 c1) "int32" undef;
      load (ca 16 c1) "cap16" undef;
      store (ca 16 c1) (int 1) "int32" done_;
      free (VCap c1) (is (un c1));
    ]

let () = finish "stack"
