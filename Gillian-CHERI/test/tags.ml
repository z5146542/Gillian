(* The tag of a capability in memory: the block in which every set bit is in its
   place, and the load and store over it. The parts are the examples of the Rocq
   under their names (bot_theories/Stacks/Cheri/CheriPlaced.v [Examples_16],
   CheriTagsChecks.v, CheriSymbolicChecks.v), on both halves; the last part has
   no closed form there.

   CheriTagsChecks.v runs the layer over a list of bytes made for it, and here it
   runs over the stack's memory: "below" is a call to that memory, and "tagged"
   one through the layer, neither through the checks of a capability.

   Left out, with the reason:
   - in [no_capability] the load at offset 1, which the memory here refuses
     as misaligned ([capability_misaligned]) and the list of bytes does not. *)

open Cse_concrete.Val
open Both
open Conc.CapValue

let z = Z.of_int
let int n = VInt (z n)
let new_cap b n = Conc.CheriAuthorise.new_cap b Z.zero (z n)
let c1 = new_cap "1" 32
let c2 = new_cap "2" 32
let u1 = VCap (untag c1)
let frag i c = fragment (z i) c
let at o = VPtr ("1", z o)
let done_ = Answers []
let answers v = Answers [ v ]
let u8 = "int8unsigned"
let i8 = "int8signed"
let load act o ch expected = (act, [ at o; VString ch ], expected)
let store act o v ch expected = (act, [ at o; v; VString ch ], expected)
let get o ch v = load (Tagged Load) o ch (answers v)
let get_below o ch v = load (Below Load) o ch (answers v)
let set o v ch = store (Tagged Store) o v ch done_
let set_below o v ch = store (Below Store) o v ch done_
let plays name st script = ignore (play name st script : state)

let sub_err outs =
  Failed_below ([ VString "map-lookup err: sub"; VLoc "1" ] @ outs)

let block_err err = sub_err [ VString "free sub: err"; VString err ]

(* a block of 32 undefined bytes, and a second *)
let fresh =
  let alloc b =
    (Layer (Checked Checked_alloc), [ int 32 ], answers (VCap (new_cap b 32)))
  in
  play "fresh" empty [ alloc "1"; alloc "2" ]

(* {1 CheriPlaced.v} *)

let c = { c1 with cap_store_local = false }

let () =
  plays "store_refused" fresh
    [
      store (Below Store) 17 (frag 0 c) u8 (block_err "misplaced");
      set_below 16 (frag 0 c) u8;
      set_below 17 (frag 0 (untag c)) u8;
      store (Below Store) 17 (frag 16 (untag c)) u8 (block_err "misplaced");
      store (Below Store) 17 (frag (-1) (untag c)) u8 (block_err "misplaced");
      set_below 0 (VCap c) "cap16";
    ];
  plays "capability_misaligned" fresh
    [
      store (Below Store) 4 (VCap c) "cap16" (block_err "misaligned");
      load (Below Load) 4 "cap16" (block_err "misaligned");
    ];
  (* [bit_out_of_place], of CheriChecks.v *)
  plays "bit_out_of_place" fresh
    [
      set_below 2 (frag 2 c2) u8;
      store (Below Store) 3 (frag 2 c2) u8 (block_err "misplaced");
      set_below 3 (frag 2 (untag c2)) u8;
    ];
  (* A list that is no fragment. No program stores one, as the checks refuse
     it. *)
  let odd = VList [ int 5; int 6; int 7 ] in
  let conc, answer = conc_step fresh (Below Store) [ at 0; odd; VString u8 ] in
  check "a list that is no fragment"
    (answer = block_err "misplaced" && conc = fresh.conc)

(* {1 CheriTagsChecks.v} *)

let holds = play "holds" fresh [ set 0 (VCap c1) "cap16" ]

(* a copy of [n] bytes from offset 0 to 16, one at a time, each load answering
   [byte] *)
let copy ~get ~set ch byte =
  List.concat
    (List.init 16 (fun i -> [ get i ch (byte i); set (16 + i) (byte i) ch ]))

let () =
  plays "loaded_as_stored" holds [ get 0 "cap16" (VCap c1) ];
  plays "copied_by_bytes, below" holds
    (copy ~get:get_below ~set:set_below u8 (fun i -> frag i c1)
    @ [ get_below 16 "cap16" (VCap c1) ]);
  plays "copied_by_bytes" holds
    (copy ~get ~set u8 (fun i -> frag i (untag c1))
    @ [ get 16 "cap16" u1; get 0 "cap16" (VCap c1) ]);
  plays "copied_by_signed_bytes, below" holds
    (copy ~get:get_below ~set:set_below i8 (fun _ -> VNull)
    @ [ get_below 16 "cap16" VNull ]);
  plays "copied_by_signed_bytes" holds
    (copy ~get ~set i8 (fun i -> frag i (untag c1))
    @ [ get 16 "cap16" u1; get 0 "cap16" (VCap c1) ]);
  plays "copied_by_half" holds
    [ get 3 u8 (frag 3 (untag c1)); get_below 3 u8 (frag 3 c1) ];
  plays "copied_by_half, stored" fresh
    [
      set 3 (frag 3 c1) u8;
      get 3 u8 (frag 3 (untag c1));
      get_below 3 u8 (frag 3 (untag c1));
    ];
  plays "signed_byte" holds
    [ get_below 3 i8 VNull; get 3 i8 (frag 3 (untag c1)) ];
  plays "signed_byte, stored" fresh
    [ set 3 (frag 3 c1) i8; get_below 3 u8 (frag 3 (untag c1)) ];
  plays "signed_byte, stored below" fresh
    [ set_below 3 (frag 3 c1) i8; get_below 3 u8 VNull ];
  plays "signed_number" fresh
    [
      set 5 (int (-7)) i8;
      get 5 i8 (int (-7));
      get 5 u8 (int 249);
      get 6 i8 VNull;
    ];
  plays "mixed_bits" holds
    [ set 5 (frag 5 c1) u8; get_below 0 "cap16" VNull; get 0 "cap16" u1 ];
  List.iter
    (fun (name, v) ->
      plays ("no_capability, " ^ name) holds [ set 5 v u8; get 0 "cap16" VNull ])
    [
      ("another's byte", frag 5 c2);
      ("a byte out of its place", frag 6 c1);
      ("a plain byte", int 7);
      ("undefined", VNull);
    ];
  (* the last byte is looked at as the others *)
  plays "no_capability, another's last byte" holds
    [ set 15 (frag 15 c2) u8; get 0 "cap16" VNull ];
  plays "mixed_bits, the last byte" holds
    [ set 15 (frag 15 c1) u8; get_below 0 "cap16" VNull; get 0 "cap16" u1 ];
  plays "no_capability" fresh [ get 0 "cap16" VNull ];
  let zeroed = play "null 1" fresh [ set 0 (int 0) "cap16" ] in
  plays "null" zeroed
    [
      get_below 0 u8 (int 0);
      get_below 15 u8 (int 0);
      get_below 16 u8 VNull;
      get 0 "cap16" (int 0);
      set 5 (int 7) u8;
      get 0 "cap16" VNull;
      get_below 0 "cap16" (VInt (Z.shift_left (z 7) 40));
    ];
  plays "plain_bytes" fresh
    [
      set 5 (int 7) u8;
      get 5 u8 (int 7);
      set 4 (int 7) "int32";
      get 4 "int32" (int 7);
    ];
  plays "plain_bytes, of a capability" holds [ get 4 "int32" VNull ];
  plays "refused_below" holds
    [
      load (Tagged Load) 0 "int7" (block_err "chunk");
      load (Tagged Load) 32 "cap16"
        (sub_err [ VString "free sub: err"; VString "outofbounds" ]);
    ];
  (* A read of sixteen bytes misses where the first of them is not held. *)
  plays "refused_below, held in part" half
    [ load (Tagged Load) 16 "cap16" Missed ];
  (* [both_layers]: 7 stored and loaded through the checks, and the block freed *)
  let at_ofs o = VCap (set_addr (z o) c1) in
  let through a args r = (Layer (Checked a), args, r) in
  plays "both_layers" fresh
    [
      through Checked_store [ at_ofs 28; int 7; VString "int32" ] done_;
      through Checked_load [ at_ofs 28; VString "int32" ] (answers (int 7));
      through Checked_load [ at_ofs 31; VString u8 ] (answers (int 0));
      through Checked_load
        [ at_ofs 32; VString "int32" ]
        (Refused "LengthViolation");
      (Layer Checked_free, [ VCap c1 ], answers u1);
      through Checked_load
        [ at_ofs 28; VString "int32" ]
        (sub_err [ VString "free sub: use after free" ]);
    ]

(* {1 With an unknown}

   The rest is the symbolic half's. *)

open Gil_syntax
open Monadic

let i = Expr.int
let lv x = Expr.LVar x
let name s = Expr.string s
let in_first v = expr_of (loc_in fresh.locs) v

let typed types facts st =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, ty) -> Engine.Type_env.update gamma x ty) types;
  {
    st with
    pc = Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ();
  }

(* the paths of the calls one after the other, with what each last call that
   went well answered *)
let rec paths_of st = function
  | [] -> [ (st, []) ]
  | (act, args) :: calls ->
      List.concat_map
        (fun b ->
          match Branch.value b with
          | Ok (symb, outs) -> (
              let st = { st with symb; pc = Branch.pc b } in
              match calls with
              | [] -> [ (st, outs) ]
              | _ -> paths_of st calls)
          | Error _ -> [])
        (symb_run st act args)

let both_hold a b = a && b
let some bs test = bs <> [] && List.for_all test bs

let entails pc facts =
  List.for_all (fun f -> not (FOSolver.sat ~pc (Expr.Infix.not f))) facts

(* CheriSymbolicChecks.v [store_load], [store_untagged], [load_past_the_end]: an
   unknown capability of a known block and an unknown number. A block that is
   not known is not looked for among those held. *)
let () =
  let open Expr.Infix in
  let block =
    play "store_load 1" empty
      [
        ( Layer (Checked Checked_alloc),
          [ int 8 ],
          answers (VCap (new_cap "1" 8)) );
      ]
  in
  let cap = VCap (new_cap "1" 8) in
  plays "store_load_at_values" block
    [
      (Layer (Checked Checked_store), [ cap; int 7; VString u8 ], done_);
      (Layer (Checked Checked_load), [ cap; VString u8 ], answers (int 7));
    ];
  let c = lv "#c" and n = lv "#x" in
  let types = [ ("#c", Type.ListType); ("#x", Type.IntType) ] in
  let is_cap = Symb.CapValue.is_cap c in
  let known = Symb.CapValue.block c == loc_in block.locs "1" in
  let ofs = Symb.CapValue.ofs c in
  let address = [ i 0 <= ofs; ofs < Expr.int_z (Z.shift_left Z.one 64) ] in
  let st =
    typed types ([ is_cap; known; i 0 <= n; n < i 256 ] @ address) block
  in
  let ends = paths_of st in
  let call a args = (Layer (Checked a), args) in
  let field f = Symb.CapValue.field f c in
  let stored =
    ends
      [
        call Checked_store [ c; EList [ name "int"; n ]; name u8 ];
        call Checked_load [ c; name u8 ];
      ]
  in
  check "store_load, a path" (stored <> []);
  List.iter
    (fun ((st : state), outs) ->
      check "store_load"
        (match outs with
        | [ Expr.EList [ _; v ] ] ->
            entails st.pc
              [
                v == n;
                field Tag;
                Symb.CapValue.perm CPStore c;
                Symb.CapValue.perm CPLoad c;
                Symb.CapValue.(base c <= ofs c);
                Symb.CapValue.(ofs c + i 1 <= base c + length c);
              ]
        | _ -> false))
    stored;
  let refused act args err fact =
    List.exists
      (fun b ->
        match Branch.value b with
        | Error (Symb.CheriActions.Refused e) ->
            both_hold (String.equal e err) (entails (Branch.pc b) [ fact ])
        | _ -> false)
      (symb_run st (Layer (Checked act)) args)
  in
  check "store_untagged"
    (refused Checked_store
       [ c; EList [ name "int"; n ]; name u8 ]
       "TagViolation"
       (not (field Tag)));
  check "load_past_the_end"
    (refused Checked_load
       [ c; name u8 ]
       "LengthViolation"
       Symb.CapValue.(not (base c <= ofs c && ofs c + i 1 <= base c + length c)))

(* [store_asks]: which paths a store of one unknown byte below has, by the
   kinds of value. The Rocq's six cases are the kinds with the answers; the
   kinds that end the same way at no further test are one path here or more, and
   each must know its reason. *)
let () =
  let open Expr.Infix in
  let o = lv "#o" and x = lv "#x" in
  let ptr = Expr.EList [ loc_in fresh.locs "1"; o ] in
  let ofs = [ ("#o", Type.IntType) ] in
  let addresses = [ i 0 <= o; o < Expr.int_z (Z.shift_left Z.one 64) ] in
  paths "store_asks, an integer" fresh ~types:ofs ~facts:addresses (Below Store)
    [ ptr; EList [ name "int"; i 5 ]; name u8 ]
    [ ("ok", i 0 <= o && o < i 32); ("below", not (i 0 <= o && o < i 32)) ];
  let place = Symb.CheriPlaced.in_place o x in
  let bs =
    symb_run
      (typed
         (("#x", Type.ListType) :: ofs)
         [ Symb.CapValue.is_fragment x; i 0 <= o; o < i 32 ]
         fresh)
      (Below Store)
      [ ptr; x; name u8 ]
  in
  let good, bad = List.partition (fun b -> Result.is_ok (Branch.value b)) bs in
  check "store_asks, a fragment in its place"
    (some good (fun b -> entails (Branch.pc b) [ place ]));
  check "store_asks, a fragment out of its place"
    (some bad (fun b -> entails (Branch.pc b) [ not place ]));
  let lists =
    symb_run
      (typed (("#x", Type.ListType) :: ofs) [ i 0 <= o; o < i 32 ] fresh)
      (Below Store)
      [ ptr; x; name u8 ]
  in
  let ok_or_refused b =
    let pc = Branch.pc b in
    if Result.is_ok (Branch.value b) then
      Stdlib.not (FOSolver.sat ~pc (Symb.CapValue.is_fragment x && not place))
    else Stdlib.not (FOSolver.sat ~pc (Symb.CapValue.is_fragment x && place))
  in
  check "store_asks, an unknown list" (List.for_all ok_or_refused lists)

(* [capability_held], [byte_held], [capability_condition]: what a resource says
   of the place of its value. A precondition that holds nowhere is a path whose
   facts contradict each other. *)
let () =
  let open Expr.Infix in
  let single ?(types = []) o ch v facts =
    let st = typed types facts fresh in
    let p = Option.get (Symb_stack.pred_from_str "single") in
    let loc = Expr.Lit (Loc (key "9")) in
    Delayed.resolve ~curr_pc:st.pc
      (Symb_stack.produce p empty.symb [ loc; i o; name ch; v ])
  in
  let tagged = in_first (VCap c1) and bare = in_first u1 in
  let byte k c = in_first (frag k c) in
  let held name o ch v expected =
    check name (Bool.equal (some (single o ch v []) (fun _ -> true)) expected)
  in
  held "capability_held, at 32" 32 "cap16" tagged true;
  held "capability_held, at 4" 4 "cap16" tagged false;
  held "capability_held, untagged at 4" 4 "cap16" bare true;
  held "byte_held, at 16" 16 u8 (byte 0 c1) true;
  held "byte_held, at 17" 17 u8 (byte 0 c1) false;
  held "byte_held, untagged at 17" 17 u8 (byte 0 (untag c1)) true;
  held "byte_held, no byte's index" 17 u8 (byte 16 (untag c1)) false;
  let x = lv "#x" in
  let types = [ ("#x", Type.ListType) ] in
  let at o fact =
    List.exists
      (fun b -> FOSolver.sat ~pc:(Branch.pc b) fact)
      (single ~types o "cap16" x [ Symb.CapValue.is_cap x; fact ])
  in
  let tag = Symb.CapValue.tag x in
  check "capability_condition, at 32, on" (at 32 tag);
  check "capability_condition, at 32, off" (at 32 (not tag));
  check "capability_condition, at 4, on" (Bool.equal (at 4 tag) false);
  check "capability_condition, at 4, off" (at 4 (not tag))

(* What is loaded and what is not told: a byte of unknown value, loaded through
   the layer, has its bit cleared, and is in its place below. *)
let () =
  let x = lv "#x" in
  let st = typed [ ("#x", Type.ListType) ] [ Symb.CapValue.is_cap x ] fresh in
  let through =
    paths_of st
      [
        (Tagged Store, [ in_first (at 0); x; name "cap16" ]);
        (Tagged Load, [ in_first (at 5); name u8 ]);
      ]
  in
  check "a byte of an unknown capability"
    (match through with
    | [ (st, [ f ]) ] ->
        let same a b = Expr.Infix.(a == b) in
        let c = Symb.CapValue.fragment_cap f in
        entails st.pc
          [
            same (Symb.CapValue.index f) (i 5);
            Expr.Infix.not (Symb.CapValue.tag c);
            same (Symb.CapValue.base c) (Symb.CapValue.base x);
          ]
    | _ -> false);
  let whole =
    paths_of st
      [
        (Tagged Store, [ in_first (at 0); x; name "cap16" ]);
        (Tagged Load, [ in_first (at 0); name "cap16" ]);
      ]
  in
  check "an unknown capability, stored and loaded"
    (match whole with
    | [ (_, [ v ]) ] -> Expr.equal v x
    | _ -> false)

(* The two layers over a memory whose every answer is an unknown value [x]. What
   they ask of [x] leaves a path for each kind of value that it may be: under "x
   is not a fragment" alone the engine finds none for an integer. *)
let () =
  let open Monadic in
  let module DR = Delayed_result in
  let open Expr.Infix in
  let x = lv "#x" and o = lv "#o" in
  let module Tree = Symb.CheriMemory.Tree in
  let module Placed = Symb.CheriPlaced.Make (struct
    include Tree

    let execute_action _ blk _ = DR.ok (blk, [ x ])
  end) in
  let module Unknown = struct
    include Symb_stack.Below

    let run _ s _ = DR.ok (s, [ x ])
  end in
  let module Tags = Symb.CheriTags.Make (Unknown) in
  let module Checks = Symb.CheriAuthorise.Make (Unknown) in
  let ptr = in_first (at 0) in
  let no_cap_load = in_first (VCap { c1 with cap_load = false }) in
  let ends d pc = List.map Branch.pc (Delayed.resolve ~curr_pc:pc d) in
  let load_placed =
    let load = Option.get (Placed.action_from_str "load") in
    Placed.execute_action load (Placed.empty ()) [ name u8; o ]
  in
  let resource ch =
    let p = Option.get (Symb_stack.pred_from_str "single") in
    let loc = Expr.Lit (Loc (key "9")) in
    Symb_stack.produce p empty.symb [ loc; i 0; name ch; x ]
  in
  let tagged a args = ends (Tags.run a empty.symb args) in
  let runs =
    [
      ("a load at one byte", tagged Load [ ptr; name u8 ]);
      ("a load at the signed byte", tagged Load [ ptr; name i8 ]);
      ( "a byte read again",
        ends (Tags.byte empty.symb ptr (fun s f -> DR.ok (s, [ f ]))) );
      ("a store at one byte", tagged Store [ ptr; x; name u8 ]);
      ("a load of a placed byte", ends load_placed);
      ("a resource at one byte", ends (resource u8));
      ("a load at the capability's chunk", tagged Load [ ptr; name "cap16" ]);
      ("a resource at the capability's chunk", ends (resource "cap16"));
      ( "a load that clears, at the capability's chunk",
        ends (Checks.load empty.symb no_cap_load (name "cap16")) );
    ]
  in
  let is_int = Symb.CheriActions.is_int x in
  let lists =
    [
      ("an integer", is_int);
      ("NULL", Symb.CheriActions.is_null x);
      ("another integer", is_int && i 0 < Symb.CheriActions.number x);
    ]
  in
  let offsets = [ i 0 <= o; o < i 32 ] in
  (* A question may record a type in the path that it is asked of, so each has a
     copy. One that has no type there is about a value that the path rules out. *)
  let allows fact pc =
    try FOSolver.sat ~pc:(Pc.copy pc) fact with _ -> false
  in
  List.iter
    (fun (typing, types, kinds) ->
      let pc = (typed (("#o", Type.IntType) :: types) offsets fresh).pc in
      List.iter
        (fun (run, ends) ->
          let own =
            if String.ends_with ~suffix:"chunk" run then
              ("a capability", Symb.CapValue.is_cap x)
            else ("a fragment", Symb.CapValue.is_fragment x)
          in
          let ends = ends (Pc.copy pc) in
          List.iter
            (fun (kind, fact) ->
              check
                (Fmt.str "%s, %s, a path for %s" run typing kind)
                (List.exists (allows fact) ends))
            (own :: kinds))
        runs)
    [
      ("untyped", [], ("undefined", Symb.CheriActions.is_undef x) :: lists);
      ("a list", [ ("#x", Type.ListType) ], lists);
    ];
  let fragment = Symb.CapValue.is_fragment x in
  let pc = (typed [ ("#o", Type.IntType) ] (fragment :: offsets) fresh).pc in
  let ends = ends load_placed pc in
  check "saction_found, a loaded byte"
    (some ends (fun pc -> entails pc [ Symb.CheriPlaced.in_place o x ]))

let () = finish "tags"
