(* The concrete memory (Cse_memory.Cse_concrete) against the Rocq it follows.

   1. Every closed computation of bot_theories/ShapedTreeChecks.v,
      ShapedMemoryChecks.v and PtrArrayChecks.v's concrete section, with the
      same inputs and the stated result, translated value by value; where a
      check states a tree, the whole tree is compared, its shape included.
   2. Runs the check files do not state, each with the result Rocq computes
      for it ([Eval vm_compute] of [Shaped_Memory_F CC_UX]'s [step] on the
      same actions); the comment on each names what it runs.
   3. The port's float single, which the Rocq does not have
      ([GILLIAN_PORT.md] §8): what a load at a float chunk reads over each
      kind of content, alone and through the step.

   The translation. A key [k] of the Rocq's map is the location [$l<k+1>],
   so the pointer [VPtr p o] is [VPtr ("$l<p>", o)], and the key [VNat k] in
   an error's outputs is [VLoc "$l<k+1>"]. A chunk [(true, 3)] is [Mint64],
   [(true, 2)] [Mint32], [(false, 1)] [Mint16unsigned], [(true, 0)]
   [Mint8signed], [(false, 0)] [Mint8unsigned]. The single is CompCert's
   full single, undefined over the integer-or-pointer single:
   ShapedTreeChecks.v runs the undefined single over the integer single
   alone, whose value [VInner z] is [Inner (Inner z)] here; no run there
   reaches a pointer, so the trees are the same. A run [Compact UUndef k] is
   [Compact (UUndef, k)]. *)

open Cse_memory.Cse_concrete
open PointerMemory
module ST = ShapedTree
module SM = ShapedMemory
module CN = CompactNode
module AN = ArrayNode
module U = UndefinedSingle
module S = PtrSingle
module V = Val
module Chunk = Cse_memory.Chunk
open TreeNode

let failures = ref 0
let checks = ref 0

let check name ok ~show =
  incr checks;
  if ok then Fmt.pr "PASS %s@." name
  else (
    incr failures;
    Fmt.pr "FAIL %s@.%s@." name (show ()))

(* ------------------------------------------------------------------ *)
(* Building the expected values                                       *)
(* ------------------------------------------------------------------ *)

let z = Z.of_int
let und k = Owned (CN.Compact (U.UUndef, z k))
let not_owned = NotOwned NotOwnedTotally
let partly = NotOwned NotOwnedPartially
let defined n = Owned (CN.FromArray n)
let single v ch = defined (AN.Single_node (v, ch))
let array vs ch = defined (AN.Array_node (vs, ch))
let inner i = U.Inner (S.Inner (z i))
let undef = U.Undefined
let piece p o fi = U.Inner (S.Piece ("$l" ^ string_of_int p, z o, fi))
let leaf n lo hi = ST.Leaf (n, z lo, z hi)
let branch n lo hi l r = ST.Branch (Lazy.from_val n, z lo, z hi, l, r)
let key k = "$l" ^ string_of_int (k + 1)
let ptr p o = V.VPtr ("$l" ^ string_of_int p, z o)
let x = 16909060 (* 0x01020304 *)
let xn = single (inner x) Mint32
let bytes bs = array (List.map inner bs) Mint8unsigned

let x_halves lo =
  branch xn lo (lo + 4)
    (leaf (bytes [ 4; 3 ]) lo (lo + 2))
    (leaf (bytes [ 2; 1 ]) (lo + 2) (lo + 4))

(* ------------------------------------------------------------------ *)
(* Comparing and printing                                             *)
(* ------------------------------------------------------------------ *)

let pp_outs = Fmt.brackets (Fmt.list ~sep:(Fmt.any ";@ ") V.pp)
let pp_state fmt (s : ST.t) = ST.pp fmt s

let equal_step (a : (V.coutcome * ST.t * V.t list) option) b =
  match (a, b) with
  | Some (c1, s1, o1), Some (c2, s2, o2) ->
      V.equal_coutcome c1 c2 && ST.equal s1 s2 && List.equal V.equal o1 o2
  | None, None -> true
  | _ -> false

let pp_step fmt = function
  | Some (co, s, outs) ->
      Fmt.pf fmt "@[<v>%a %a@,%a@]" V.pp_coutcome co pp_outs outs pp_state s
  | None -> Fmt.string fmt "None"

let check_step name expected actual =
  check name (equal_step expected actual) ~show:(fun () ->
      Fmt.str "  expected: @[%a@]@.  actual:   @[%a@]" pp_step expected pp_step
        actual)

let equal_entry (a : SM.Free.t) (b : SM.Free.t) =
  match (a, b) with
  | SM.Free.SL (o1, s1), SM.Free.SL (o2, s2) ->
      Option.equal Int.equal o1 o2 && ST.equal s1 s2
  | SM.Free.SR, SM.Free.SR | SM.Free.SZERO, SM.Free.SZERO -> true
  | _ -> false

let equal_mem (m1 : SM.t) (m2 : SM.t) =
  SM.Map.SMap.equal equal_entry m1.blocks m2.blocks

let pp_mem_step fmt (co, mu, outs) =
  Fmt.pf fmt "@[<v>%a %a@,%a@]" V.pp_coutcome co pp_outs outs SM.pp mu

let check_mem name (co, mu, outs) (co', mu', outs') =
  check name
    (V.equal_coutcome co co' && equal_mem mu mu'
    && List.equal V.equal outs outs')
    ~show:(fun () ->
      Fmt.str "  expected: @[%a@]@.  actual:   @[%a@]" pp_mem_step
        (co, mu, outs) pp_mem_step (co', mu', outs'))

let check_entry name (expected : SM.Free.t) (actual : SM.Free.t) =
  check name (equal_entry expected actual) ~show:(fun () ->
      Fmt.str "  expected: @[%a@]@.  actual:   @[%a@]" SM.pp_entry expected
        SM.pp_entry actual)

let check_outs name (co, outs) (co', outs') =
  check name
    (V.equal_coutcome co co' && List.equal V.equal outs outs')
    ~show:(fun () ->
      Fmt.str "  expected: %a %a@.  actual:   %a %a" V.pp_coutcome co pp_outs
        outs V.pp_coutcome co' pp_outs outs')

let check_bool name expected actual =
  check name (Bool.equal expected actual) ~show:(fun () ->
      Fmt.str "  expected %b, got %b" expected actual)

(* ------------------------------------------------------------------ *)
(* ShapedTreeChecks.v                                                 *)
(* ------------------------------------------------------------------ *)

let then_step r a vs =
  match r with
  | Some (_, s, _) -> ST.step s a vs
  | None -> None

let state_of = function
  | Some (_, s, _) -> s
  | None -> (None, None)

(* [canon_leaves]: one leaf per cell; here the cells, read off the leaves *)
let cells_of_state ((otr, _) : ST.t) =
  match otr with
  | Some tr -> ST.leaf_cells tr
  | None -> []

let byte_cell b = Some (U.CInner (S.CInner (z b)))
let undef_cells n = List.init n (fun _ -> Some U.CUndefined)
let x_cells = List.map byte_cell [ 4; 3; 2; 1 ]

let check_cells name expected (s : ST.t) =
  let actual = cells_of_state s in
  let pp =
    Fmt.(brackets (list ~sep:(any "; ") (option ~none:(any "-") CN.pp_cell)))
  in
  check name
    (List.equal (Option.equal CN.equal_cell) expected actual)
    ~show:(fun () ->
      Fmt.str "  expected: %a@.  actual:   %a" pp expected pp actual)

let shaped_tree_checks () =
  let alloc8 =
    match ST.cmm_init [ VInt (z 8) ] with
    | Some s -> s
    | None -> (None, None)
  in
  (* alloc8_tree *)
  check_step "ShapedTreeChecks.alloc8_tree"
    (Some (V.Cout_ok, (Some (leaf (und 8) 0 8), Some (z 8)), []))
    (Some (V.Cout_ok, alloc8, []));
  (* (A) run_A_store_tree, run_A_load *)
  let run_A_store =
    ST.step alloc8 Mutate [ VNat Z.zero; VInt (z x); VString "int32" ]
  in
  let x_undef = array [ inner x; undef ] Mint32 in
  check_step "ShapedTreeChecks.run_A_store_tree"
    (Some
       ( V.Cout_ok,
         (Some (branch x_undef 0 8 (leaf xn 0 4) (leaf (und 4) 4 8)), Some (z 8)),
         [] ))
    run_A_store;
  let run_A =
    then_step run_A_store Lookup [ VNat (z 2); VString "int16unsigned" ]
  in
  let run_A_tree = branch x_undef 0 8 (x_halves 0) (leaf (und 4) 4 8) in
  check_step "ShapedTreeChecks.run_A_load"
    (Some (V.Cout_ok, (Some run_A_tree, Some (z 8)), [ VInt (z 258) ]))
    run_A;
  (* (B) run_B_first_tree, run_B_tree *)
  let run_B_first =
    ST.step alloc8 Lookup [ VNat (z 2); VString "int16unsigned" ]
  in
  check_step "ShapedTreeChecks.run_B_first_tree"
    (Some
       ( V.Cout_ok,
         ( Some
             (branch (und 8) 0 8
                (leaf (und 2) 0 2)
                (branch (und 6) 2 8 (leaf (und 2) 2 4) (leaf (und 4) 4 8))),
           Some (z 8) ),
         [ VNull ] ))
    run_B_first;
  let run_B = then_step run_B_first Lookup [ VNat Z.zero; VString "int32" ] in
  check_step "ShapedTreeChecks.run_B_tree"
    (Some
       ( V.Cout_ok,
         ( Some (branch (und 8) 0 8 (leaf (und 4) 0 4) (leaf (und 4) 4 8)),
           Some (z 8) ),
         [ VNull ] ))
    run_B;
  (* (C) run_C_source, run_C_tree *)
  let payload = ST.load_subtree_step (state_of run_A) Z.zero (z 4) in
  let equal_payload a b =
    match (a, b) with
    | Some (c1, w1), Some (c2, w2) ->
        V.equal_coutcome c1 c2 && Option.equal ST.equal_tree w1 w2
    | None, None -> true
    | _ -> false
  in
  let pp_payload fmt = function
    | Some (co, Some w) -> Fmt.pf fmt "%a %a" V.pp_coutcome co ST.pp_tree w
    | Some (co, None) -> Fmt.pf fmt "%a no tree" V.pp_coutcome co
    | None -> Fmt.string fmt "None"
  in
  let expected_payload = Some (V.Cout_ok, Some (x_halves 0)) in
  check "ShapedTreeChecks.run_C_source" (equal_payload expected_payload payload)
    ~show:(fun () ->
      Fmt.str "  expected: %a@.  actual:   %a" pp_payload expected_payload
        pp_payload payload);
  let co, run_C = ST.store_subtree_step (state_of run_A) (z 4) (x_halves 0) in
  let xx = array [ inner x; inner x ] Mint32 in
  check_step "ShapedTreeChecks.run_C_tree"
    (Some
       ( V.Cout_ok,
         (Some (branch xx 0 8 (x_halves 0) (x_halves 4)), Some (z 8)),
         [] ))
    (Some (co, run_C, []));
  (* (E) run_E_tree *)
  let run_E = ST.step alloc8 Mutate [ VNat Z.zero; VUndef; VString "int32" ] in
  check_step "ShapedTreeChecks.run_E_tree"
    (Some
       ( V.Cout_ok,
         ( Some
             (branch
                (array [ undef; undef ] Mint32)
                0 8
                (leaf (single undef Mint32) 0 4)
                (leaf (und 4) 4 8)),
           Some (z 8) ),
         [] ))
    run_E;
  (* the canonical leaves, one per cell *)
  check_cells "ShapedTreeChecks.alloc8_canon" (undef_cells 8) alloc8;
  check_cells "ShapedTreeChecks.run_A_canon"
    (x_cells @ undef_cells 4)
    (state_of run_A);
  check_cells "ShapedTreeChecks.run_B_canon" (undef_cells 8) (state_of run_B);
  check_cells "ShapedTreeChecks.run_C_canon" (x_cells @ x_cells) run_C;
  check_cells "ShapedTreeChecks.run_E_canon" (undef_cells 8) (state_of run_E)

(* ------------------------------------------------------------------ *)
(* ShapedMemoryChecks.v                                               *)
(* ------------------------------------------------------------------ *)

let live ?(level = 3) tr bnd =
  SM.Map.set_entry (key 0)
    (SM.Free.SL (Some level, (Some tr, Some (z bnd))))
    SM.initial

let mem_then (_, mu, _) a vs = SM.step mu a vs
let ok_empty mu = (V.Cout_ok, mu, ([] : V.t list))

let shaped_memory_checks () =
  let run_alloc = SM.step SM.initial SM.alloc [ VInt (z 8) ] in
  check_mem "ShapedMemoryChecks.run_alloc_state"
    (V.Cout_ok, live (leaf (und 8) 0 8) 8, [ ptr 1 0 ])
    run_alloc;
  let run_store =
    mem_then run_alloc SM.store [ ptr 1 0; VInt (z x); VString "int32" ]
  in
  let x_undef = array [ inner x; undef ] Mint32 in
  check_mem "ShapedMemoryChecks.run_store_state"
    (ok_empty (live (branch x_undef 0 8 (leaf xn 0 4) (leaf (und 4) 4 8)) 8))
    run_store;
  let run_load =
    mem_then run_store SM.load [ ptr 1 2; VString "int16unsigned" ]
  in
  check_mem "ShapedMemoryChecks.run_load_state"
    ( V.Cout_ok,
      live (branch x_undef 0 8 (x_halves 0) (leaf (und 4) 4 8)) 8,
      [ VInt (z 258) ] )
    run_load;
  let run_move = mem_then run_load SM.move [ ptr 1 4; ptr 1 0; VInt (z 4) ] in
  let xx = array [ inner x; inner x ] Mint32 in
  check_mem "ShapedMemoryChecks.run_move_state"
    (ok_empty (live (branch xx 0 8 (x_halves 0) (x_halves 4)) 8))
    run_move;
  let run_free = mem_then run_move SM.free [ ptr 1 0 ] in
  let freed = SM.Map.set_entry (key 0) SM.Free.SR SM.initial in
  check_mem "ShapedMemoryChecks.run_free_state" (ok_empty freed) run_free;
  (* valid_live, valid_freed, valid_unbounded *)
  let valid_last = [ ptr 1 7; V.VBool false ] in
  check_mem "ShapedMemoryChecks.valid_live"
    (V.Cout_ok, live (branch xx 0 8 (x_halves 0) (x_halves 4)) 8, [ VBool true ])
    (mem_then run_move SM.valid_pointer valid_last);
  check_mem "ShapedMemoryChecks.valid_freed"
    (V.Cout_ok, freed, [ VBool false ])
    (mem_then run_free SM.valid_pointer valid_last);
  let unbounded =
    SM.Map.set_entry (key 0)
      (SM.Free.SL (Some 3, (Some (leaf (und 4) 0 4), None)))
      SM.initial
  in
  check_mem "ShapedMemoryChecks.valid_unbounded (strict)"
    ( V.Cout_miss,
      unbounded,
      [
        VString "map-lookup miss: sub";
        VLoc (key 0);
        VString "free sub: miss";
        VString "valid: miss";
      ] )
    (SM.step unbounded SM.valid_pointer [ ptr 1 4; VBool false ]);
  check_mem "ShapedMemoryChecks.valid_unbounded (weak)"
    (V.Cout_ok, unbounded, [ VBool true ])
    (SM.step unbounded SM.valid_pointer [ ptr 1 4; VBool true ]);
  (* alloc4 *)
  check_step "ShapedMemoryChecks.alloc4"
    (Some (V.Cout_ok, (Some (leaf (und 4) 0 4), Some (z 4)), []))
    (Option.map (fun s -> (V.Cout_ok, s, [])) (ST.cmm_init [ VInt (z 4) ]));
  (* free_refused *)
  let partial = live (leaf (und 4) 0 4) 8 in
  check_mem "ShapedMemoryChecks.free_refused"
    ( V.Cout_miss,
      partial,
      [
        VString "map-lookup miss: sub";
        VLoc (key 0);
        VString "free err: miss";
        VString "cells";
        VNat (z 4);
        VNat (z 8);
      ] )
    (SM.step partial SM.free [ ptr 1 0 ]);
  (* the run of [f] *)
  let short_x = single (inner 258) Mint16unsigned in
  let f_tree = branch partly 0 4 (leaf not_owned 0 2) (leaf short_x 2 4) in
  let f_stored =
    ( Some
        (branch
           (array [ undef; inner 258 ] Mint16unsigned)
           0 4
           (leaf (und 2) 0 2)
           (leaf short_x 2 4)),
      Some (z 4) )
  in
  check_step "ShapedMemoryChecks.f_store"
    (Some (V.Cout_ok, f_stored, []))
    (ST.step
       (Some (leaf (und 4) 0 4), Some (z 4))
       Mutate
       [ VNat (z 2); VInt (z 258); VString "int16unsigned" ]);
  let co, s =
    ST.store_subtree_step f_stored Z.zero (ST.unit_leaf Z.zero (z 2))
  in
  check_step "ShapedMemoryChecks.f_unowned"
    (Some (V.Cout_ok, (Some f_tree, Some (z 4)), []))
    (Some (co, s, []));
  check_mem "ShapedMemoryChecks.f_shaped_miss"
    ( V.Cout_miss,
      live f_tree 8,
      [
        VString "map-lookup miss: sub";
        VLoc (key 0);
        VString "free err: miss";
        VString "cells";
        VNat Z.zero;
        VNat (z 2);
        VString "cells";
        VNat (z 4);
        VNat (z 8);
      ] )
    (SM.step (live f_tree 8) SM.free [ ptr 1 0 ]);
  let gaps = ST.free_gaps (Some f_tree, Some (z 8)) in
  check "ShapedMemoryChecks.f_walk"
    (List.equal
       (fun (a, b) (c, d) -> Z.equal a c && Z.equal b d)
       [ (Z.zero, z 2); (z 4, z 8) ]
       gaps)
    ~show:(fun () ->
      Fmt.str "  got %a"
        Fmt.(list (pair ~sep:(any ",") Z.pp_print Z.pp_print))
        gaps);
  (* [covered], and the address scan it equals ([covered_spec]) *)
  let covered_spec ((op, (otr, obnd)) : SM.Perm.t) =
    match (op, obnd, otr) with
    | Some _, Some bnd, Some tr ->
        let cs = ST.leaf_cells tr in
        let n = Z.to_int bnd in
        List.length cs >= n
        && Z.equal (ST.range_lo tr) Z.zero
        && List.for_all Option.is_some (List.filteri (fun i _ -> i < n) cs)
    | Some _, Some bnd, None -> Z.equal bnd Z.zero
    | _ -> false
  in
  let whole : SM.Perm.t = (Some 3, (Some (leaf (und 8) 0 8), Some (z 8))) in
  check_bool "ShapedMemoryChecks.covers_whole (covered)" true
    (SM.Free.covered whole);
  check_bool "ShapedMemoryChecks.covers_whole (covered_spec)" true
    (covered_spec whole);
  let f4 : SM.Perm.t = (Some 3, (Some f_tree, Some (z 4))) in
  check_bool "ShapedMemoryChecks.covers_not_owned_leaf (covered)" false
    (SM.Free.covered f4);
  check_bool "ShapedMemoryChecks.covers_not_owned_leaf (covered_spec)" false
    (covered_spec f4);
  let m0 = SM.step SM.initial SM.alloc [ VInt Z.zero ] in
  check_mem "ShapedMemoryChecks.free_malloc0" (ok_empty freed)
    (mem_then m0 SM.free [ ptr 1 0 ])

(* ------------------------------------------------------------------ *)
(* PtrArrayChecks.v, concretely                                       *)
(* ------------------------------------------------------------------ *)

let ptr_array_checks () =
  (* the section's variables [b] and [o] *)
  let b = "$l7" and o = z 5 in
  let mptr : Chunk.t = Mint64 in
  let emb n = CN.FromArray n in
  let ptr_node = emb (AN.Single_node (U.Inner (S.Piece (b, o, 0)), mptr)) in
  let int_node = emb (AN.Single_node (U.Inner (S.Inner (z 5)), mptr)) in
  let ptr_int_node =
    emb
      (AN.Array_node
         ([ U.Inner (S.Piece (b, o, 0)); U.Inner (S.Inner (z 5)) ], mptr))
  in
  let frag_array fi len =
    emb
      (AN.Array_node
         ( List.init len (fun k -> U.Inner (S.Piece (b, o, fi + k))),
           Mint8unsigned ))
  in
  let show_node e a () =
    Fmt.str "  expected: %a@.  actual:   %a"
      Fmt.(option ~none:(any "None") CN.pp_node)
      e
      Fmt.(option ~none:(any "None") CN.pp_node)
      a
  in
  let check_node name e a =
    check name (Option.equal CN.equal_node e a) ~show:(show_node e a)
  in
  let check_pair name e a =
    let eq (x1, y1) (x2, y2) = CN.equal_node x1 x2 && CN.equal_node y1 y2 in
    check name (Option.equal eq e a) ~show:(fun () ->
        let pp =
          Fmt.(
            option ~none:(any "None")
              (pair ~sep:(any ", ") CN.pp_node CN.pp_node))
        in
        Fmt.str "  expected: %a@.  actual:   %a" pp e pp a)
  in
  let check_val name e a =
    check name (Option.equal V.equal e a) ~show:(fun () ->
        let pp = Fmt.(option ~none:(any "None") V.pp) in
        Fmt.str "  expected: %a@.  actual:   %a" pp e pp a)
  in
  check "PtrArrayChecks.mptr_named"
    (NodeConfig.chunk_of_string "int64" = Some mptr)
    ~show:(fun () -> "  int64 is not Mint64");
  check "PtrArrayChecks.mptr_pointer_chunk"
    (Chunk.equal NodeConfig.pointer_chunk mptr) ~show:(fun () ->
      "  the pointer chunk is not Mint64");
  check_node "PtrArrayChecks.store_ptr" (Some ptr_node)
    (CN.node_store mptr (VPtr (b, o)));
  check_node "PtrArrayChecks.store_int" (Some int_node)
    (CN.node_store mptr (VInt (z 5)));
  check_node "PtrArrayChecks.merge_ptr_int" (Some ptr_int_node)
    (Some (CN.merge ptr_node Z.zero (z 8) int_node (z 16)));
  check_pair "PtrArrayChecks.split_ptr_int_8"
    (Some (ptr_node, int_node))
    (CN.split ptr_int_node Z.zero (z 16) (z 8));
  check_val "PtrArrayChecks.load_ptr"
    (Some (VPtr (b, o)))
    (CN.node_load ptr_node mptr);
  check_val "PtrArrayChecks.load_int"
    (Some (VInt (z 5)))
    (CN.node_load int_node mptr);
  check_pair "PtrArrayChecks.split_ptr_3"
    (Some (frag_array 0 3, frag_array 3 5))
    (CN.split ptr_node Z.zero (z 8) (z 3));
  let cells = CN.node_cells (frag_array 0 3) Z.zero (z 3) in
  let expected_cells =
    Some (List.init 3 (fun k -> U.CInner (S.CFrag (b, o, k))))
  in
  check "PtrArrayChecks.frag_array_cells"
    (Option.equal (List.equal CN.equal_cell) expected_cells cells)
    ~show:(fun () -> "  the cells differ");
  (* [frag_array_load] is stated for every chunk *)
  List.iter
    (fun ch ->
      check_val
        (Fmt.str "PtrArrayChecks.frag_array_load (%a)" Chunk.pp ch)
        (Some VNull)
        (CN.node_load (frag_array 0 3) ch))
    [ Mint8signed; Mint8unsigned; Mint16signed; Mint16unsigned; Mint32; Mint64 ];
  check_node "PtrArrayChecks.rejoin_ptr" (Some ptr_node)
    (Some (CN.merge (frag_array 0 3) Z.zero (z 3) (frag_array 3 5) (z 8)))

(* ------------------------------------------------------------------ *)
(* Runs computed in Rocq                                              *)
(* ------------------------------------------------------------------ *)

(* [run]: the actions in turn; the last step's outcome and outputs, and the
   entries at keys 0 and 1 *)
let run acts =
  let mu, last =
    List.fold_left
      (fun (mu, _) (a, vs) ->
        let co, mu', outs = SM.step mu a vs in
        (mu', Some (co, outs)))
      (SM.initial, None) acts
  in
  (last, SM.Map.get_entry (key 0) mu, SM.Map.get_entry (key 1) mu)

let check_run name acts (co, outs) e0 e1 =
  let last, a0, a1 = run acts in
  (match last with
  | Some r -> check_outs (name ^ " (outcome)") (co, outs) r
  | None -> check name false ~show:(fun () -> "  no step"));
  check_entry (name ^ " (key 0)") e0 a0;
  check_entry (name ^ " (key 1)") e1 a1

let sl ?(level = 3) tr bnd : SM.Free.t =
  SM.Free.SL (Some level, (tr, Some (z bnd)))

let undef_block n = sl (Some (leaf (und n) 0 n)) n
let fresh8 = undef_block 8
let vs s = V.VString s
let pnode p o = single (piece p o 0) Mint64

let frag_bytes p o fi len =
  array (List.init len (fun k -> piece p o (fi + k))) Mint8unsigned

let frag_byte p o fi = single (piece p o fi) Mint8unsigned

(* a pointer beside four undefined bytes, merged at the pointer chunk *)
let ptr_undef p o = array [ piece p o 0; undef ] Mint64
let lift_err k rest = vs "map-lookup err: sub" :: VLoc (key k) :: rest
let lift_miss k rest = vs "map-lookup miss: sub" :: VLoc (key k) :: rest

let rocq_runs () =
  let open SM in
  let e1 =
    [
      (alloc, [ V.VInt (z 16) ]);
      (alloc, [ VInt (z 8) ]);
      (store, [ ptr 1 0; ptr 2 4; vs "int64" ]);
    ]
  in
  let e1_block =
    sl
      (Some
         (branch (ptr_undef 2 4) 0 16
            (leaf (pnode 2 4) 0 8)
            (leaf (und 8) 8 16)))
      16
  in
  (* [0]-[3]: a pointer stored at int64, read whole, at a byte, at int32 *)
  check_run "ConcExtra [0] a pointer stored at int64" e1 (V.Cout_ok, [])
    e1_block fresh8;
  check_run "ConcExtra [1] read back whole"
    (e1 @ [ (load, [ ptr 1 0; vs "int64" ]) ])
    (V.Cout_ok, [ ptr 2 4 ])
    e1_block fresh8;
  check_run "ConcExtra [2] one byte of it"
    (e1 @ [ (load, [ ptr 1 1; vs "int8unsigned" ]) ])
    (V.Cout_ok, [ VNull ])
    (sl
       (Some
          (branch (ptr_undef 2 4) 0 16
             (branch (pnode 2 4) 0 8
                (leaf (frag_byte 2 4 0) 0 1)
                (branch (frag_bytes 2 4 1 7) 1 8
                   (leaf (frag_byte 2 4 1) 1 2)
                   (leaf (frag_bytes 2 4 2 6) 2 8)))
             (leaf (und 8) 8 16)))
       16)
    fresh8;
  check_run "ConcExtra [3] its upper half at int32"
    (e1 @ [ (load, [ ptr 1 4; vs "int32" ]) ])
    (V.Cout_ok, [ VNull ])
    (sl
       (Some
          (branch (ptr_undef 2 4) 0 16
             (branch (pnode 2 4) 0 8
                (leaf (frag_bytes 2 4 0 4) 0 4)
                (leaf (frag_bytes 2 4 4 4) 4 8))
             (leaf (und 8) 8 16)))
       16)
    fresh8;
  (* [4]-[7]: the pointer moved whole, then in two pieces *)
  let two_ptrs = array [ piece 2 4 0; piece 2 4 0 ] Mint64 in
  let moved_whole =
    sl
      (Some
         (branch two_ptrs 0 16 (leaf (pnode 2 4) 0 8) (leaf (pnode 2 4) 8 16)))
      16
  in
  let e2a = e1 @ [ (move, [ ptr 1 8; ptr 1 0; VInt (z 8) ]) ] in
  check_run "ConcExtra [4] moved whole" e2a (V.Cout_ok, []) moved_whole fresh8;
  check_run "ConcExtra [5] moved whole, read"
    (e2a @ [ (load, [ ptr 1 8; vs "int64" ]) ])
    (V.Cout_ok, [ ptr 2 4 ])
    moved_whole fresh8;
  let moved_pieces =
    sl
      (Some
         (branch two_ptrs 0 16
            (leaf (pnode 2 4) 0 8)
            (branch (pnode 2 4) 8 16
               (leaf (frag_bytes 2 4 0 3) 8 11)
               (leaf (frag_bytes 2 4 3 5) 11 16))))
      16
  in
  let e2b =
    e1
    @ [
        (move, [ ptr 1 8; ptr 1 0; VInt (z 3) ]);
        (move, [ ptr 1 11; ptr 1 3; VInt (z 5) ]);
      ]
  in
  check_run "ConcExtra [6] moved in two pieces" e2b (V.Cout_ok, []) moved_pieces
    fresh8;
  check_run "ConcExtra [7] moved in two pieces, read"
    (e2b @ [ (load, [ ptr 1 8; vs "int64" ]) ])
    (V.Cout_ok, [ ptr 2 4 ])
    moved_pieces fresh8;
  (* [8]-[12]: the level dropped to 1; a store, a load and a free after it;
     a level above 3 *)
  let e3 =
    [ (alloc, [ V.VInt (z 8) ]); (drop_perm, [ ptr 1 0; VNat Z.one ]) ]
  in
  let dropped = sl ~level:1 (Some (leaf (und 8) 0 8)) 8 in
  check_run "ConcExtra [8] dropped to 1" e3 (V.Cout_ok, []) dropped
    SM.Free.SZERO;
  check_run "ConcExtra [9] a store under level 2"
    (e3 @ [ (store, [ ptr 1 0; VInt (z 7); vs "int32" ]) ])
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "perm: too low" ])
    dropped SM.Free.SZERO;
  check_run "ConcExtra [10] a load at level 1"
    (e3 @ [ (load, [ ptr 1 0; vs "int32" ]) ])
    (V.Cout_ok, [ VNull ])
    (sl ~level:1
       (Some (branch (und 8) 0 8 (leaf (und 4) 0 4) (leaf (und 4) 4 8)))
       8)
    SM.Free.SZERO;
  check_run "ConcExtra [11] a free under level 3"
    (e3 @ [ (free, [ ptr 1 0 ]) ])
    (V.Cout_err, lift_err 0 [ vs "free err: perm" ])
    dropped SM.Free.SZERO;
  check_run "ConcExtra [12] a level above 3"
    [ (alloc, [ VInt (z 8) ]); (drop_perm, [ ptr 1 0; VNat (z 4) ]) ]
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "drop_perm: args" ])
    fresh8 SM.Free.SZERO;
  (* [13]-[16]: after a free *)
  let e4 = [ (alloc, [ V.VInt (z 8) ]); (free, [ ptr 1 0 ]) ] in
  check_run "ConcExtra [13] a double free"
    (e4 @ [ (free, [ ptr 1 0 ]) ])
    (V.Cout_err, lift_err 0 [ vs "free err: double free" ])
    SM.Free.SR SM.Free.SZERO;
  check_run "ConcExtra [14] a load after free"
    (e4 @ [ (load, [ ptr 1 0; vs "int32" ]) ])
    (V.Cout_err, lift_err 0 [ vs "free sub: use after free" ])
    SM.Free.SR SM.Free.SZERO;
  check_run "ConcExtra [15] a store after free"
    (e4 @ [ (store, [ ptr 1 0; VInt Z.one; vs "int32" ]) ])
    (V.Cout_err, lift_err 0 [ vs "free sub: use after free" ])
    SM.Free.SR SM.Free.SZERO;
  check_run "ConcExtra [16] validity after free"
    (e4 @ [ (valid_pointer, [ ptr 1 0; VBool true ]) ])
    (V.Cout_ok, [ VBool false ])
    SM.Free.SR SM.Free.SZERO;
  (* [17]-[23]: misaligned, out of bounds, an interior free, absent blocks *)
  check_run "ConcExtra [17] a misaligned load"
    [ (alloc, [ VInt (z 8) ]); (load, [ ptr 1 2; vs "int32" ]) ]
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "misaligned" ])
    fresh8 SM.Free.SZERO;
  check_run "a load at a capability's chunk, which the memory at pointers lacks"
    [ (alloc, [ VInt (z 8) ]); (load, [ ptr 1 0; vs "cap16" ]) ]
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "chunk" ])
    fresh8 SM.Free.SZERO;
  check_run "a store at a capability's chunk"
    [ (alloc, [ VInt (z 8) ]); (store, [ ptr 1 0; VInt Z.one; vs "cap16" ]) ]
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "chunk" ])
    fresh8 SM.Free.SZERO;
  check_run "ConcExtra [18] a load one past the end"
    [ (alloc, [ VInt (z 8) ]); (load, [ ptr 1 8; vs "int8unsigned" ]) ]
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "outofbounds" ])
    fresh8 SM.Free.SZERO;
  check_run "ConcExtra [19] a misaligned store"
    [
      (alloc, [ VInt (z 8) ]); (store, [ ptr 1 7; VInt Z.one; vs "int16signed" ]);
    ]
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "misaligned" ])
    fresh8 SM.Free.SZERO;
  check_run "ConcExtra [20] an interior free"
    [ (alloc, [ VInt (z 8) ]); (free, [ ptr 1 4 ]) ]
    (V.Cout_err, [ vs "addr-map err: address" ])
    fresh8 SM.Free.SZERO;
  check_run "ConcExtra [21] a free of a block never allocated"
    [ (free, [ ptr 3 0 ]) ]
    (V.Cout_miss, lift_miss 2 [ vs "free err: miss"; vs "perm"; vs "bounds" ])
    SM.Free.SZERO SM.Free.SZERO;
  check_run "ConcExtra [22] a load from a block never allocated"
    [ (load, [ ptr 3 0; vs "int8signed" ]) ]
    ( V.Cout_miss,
      lift_miss 2 [ vs "free sub: miss"; vs "perm: miss"; VNat Z.one ] )
    SM.Free.SZERO SM.Free.SZERO;
  check_run "ConcExtra [23] a load from malloc(0)"
    [ (alloc, [ VInt Z.zero ]); (load, [ ptr 1 0; vs "int8signed" ]) ]
    (V.Cout_err, lift_err 0 [ vs "free sub: err"; vs "outofbounds" ])
    (sl None 0) SM.Free.SZERO;
  (* [24]-[27]: validity at the end of a block *)
  check_run "ConcExtra [24] valid at the end"
    [ (alloc, [ VInt (z 8) ]); (valid_pointer, [ ptr 1 8; VBool false ]) ]
    (V.Cout_ok, [ VBool false ])
    fresh8 SM.Free.SZERO;
  check_run "ConcExtra [25] weakly valid at the end"
    [ (alloc, [ VInt (z 8) ]); (valid_pointer, [ ptr 1 8; VBool true ]) ]
    (V.Cout_ok, [ VBool true ])
    fresh8 SM.Free.SZERO;
  check_run "ConcExtra [26] valid at the last byte"
    [ (alloc, [ VInt (z 8) ]); (valid_pointer, [ ptr 1 7; VBool false ]) ]
    (V.Cout_ok, [ VBool true ])
    fresh8 SM.Free.SZERO;
  check_run "ConcExtra [27] weakly valid in malloc(0)"
    [ (alloc, [ VInt Z.zero ]); (valid_pointer, [ ptr 1 0; VBool true ]) ]
    (V.Cout_ok, [ VBool false ])
    (sl None 0) SM.Free.SZERO;
  (* [28]-[34] *)
  check_run "ConcExtra [28] a move of size 0 between absent blocks"
    [ (move, [ ptr 5 0; ptr 6 0; VInt Z.zero ]) ]
    (V.Cout_ok, []) SM.Free.SZERO SM.Free.SZERO;
  let e7 =
    (alloc, [ V.VInt (z 4) ])
    :: List.init 4 (fun i ->
           (store, [ ptr 1 i; V.VInt (z (i + 1)); vs "int8unsigned" ]))
  in
  let b k = single (inner k) Mint8unsigned in
  let bytes_tree =
    branch
      (bytes [ 1; 2; 3; 4 ])
      0 4
      (leaf (b 1) 0 1)
      (branch
         (bytes [ 2; 3; 4 ])
         1 4
         (leaf (b 2) 1 2)
         (branch (bytes [ 3; 4 ]) 2 4 (leaf (b 3) 2 3) (leaf (b 4) 3 4)))
  in
  check_run "ConcExtra [29] four bytes stored one at a time" e7 (V.Cout_ok, [])
    (sl (Some bytes_tree) 4) SM.Free.SZERO;
  check_run "ConcExtra [30] read as an int"
    (e7 @ [ (load, [ ptr 1 0; vs "int32" ]) ])
    (V.Cout_ok, [ VInt (z 67305985) ])
    (sl (Some bytes_tree) 4) SM.Free.SZERO;
  check_run "ConcExtra [31] an undefined short over the first two"
    (e7 @ [ (store, [ ptr 1 0; VUndef; vs "int16signed" ]) ])
    (V.Cout_ok, [])
    (sl
       (Some
          (branch
             (array [ undef; undef; inner 3; inner 4 ] Mint8unsigned)
             0 4
             (leaf (single undef Mint16signed) 0 2)
             (branch (bytes [ 3; 4 ]) 2 4 (leaf (b 3) 2 3) (leaf (b 4) 3 4))))
       4)
    SM.Free.SZERO;
  check_run "ConcExtra [32] a pointer stored at int32"
    [ (alloc, [ VInt (z 8) ]); (store, [ ptr 1 0; ptr 1 0; vs "int32" ]) ]
    (V.Cout_ok, [])
    (sl
       (Some
          (branch
             (array [ undef; undef ] Mint32)
             0 8
             (leaf (single undef Mint32) 0 4)
             (leaf (und 4) 4 8)))
       8)
    SM.Free.SZERO;
  check_run "ConcExtra [33] 300 at int8signed, read at int8unsigned"
    [
      (alloc, [ VInt (z 8) ]);
      (store, [ ptr 1 0; VInt (z 300); vs "int8signed" ]);
      (load, [ ptr 1 0; vs "int8unsigned" ]);
    ]
    (V.Cout_ok, [ VInt (z 44) ])
    (sl
       (Some
          (branch
             (array (inner 44 :: List.init 7 (fun _ -> undef)) Mint8signed)
             0 8
             (leaf (single (inner 44) Mint8signed) 0 1)
             (leaf (und 7) 1 8)))
       8)
    SM.Free.SZERO;
  check_run "ConcExtra [34] -1 at int32, read at int16unsigned"
    [
      (alloc, [ VInt (z 8) ]);
      (store, [ ptr 1 0; VInt (z (-1)); vs "int32" ]);
      (load, [ ptr 1 0; vs "int16unsigned" ]);
    ]
    (V.Cout_ok, [ VInt (z 65535) ])
    (sl
       (Some
          (branch
             (array [ inner (-1); undef ] Mint32)
             0 8
             (branch
                (single (inner (-1)) Mint32)
                0 4
                (leaf (bytes [ 255; 255 ]) 0 2)
                (leaf (bytes [ 255; 255 ]) 2 4))
             (leaf (und 4) 4 8)))
       8)
    SM.Free.SZERO

(* ------------------------------------------------------------------ *)
(* The port's float single                                            *)
(* ------------------------------------------------------------------ *)

let float_checks () =
  let f32 : Chunk.t = Mfloat32 and f64 : Chunk.t = Mfloat64 in
  let fval (ch : Chunk.t) f =
    if Chunk.equal ch f32 then V.VSingle f else V.VFloat f
  in
  let other (ch : Chunk.t) = if Chunk.equal ch f32 then f64 else f32 in
  let emb n = CN.FromArray n in
  let check_load name n ch expected =
    let actual = CN.node_load n ch in
    check name (Option.equal V.equal (Some expected) actual) ~show:(fun () ->
        Fmt.str "  expected: %a@.  actual:   %a" V.pp expected
          Fmt.(option ~none:(any "None") V.pp)
          actual)
  in
  List.iter
    (fun ch ->
      let w = NodeConfig.chunk_size ch in
      let name s = Fmt.str "float load at %a: %s" Chunk.pp ch s in
      let zero_bytes = List.init w (fun _ -> inner 0) in
      check_load
        (name "a float stored at its chunk")
        (emb (AN.Single_node (U.Float 2.5, ch)))
        ch (fval ch 2.5);
      check_load (name "a run of zeros")
        (CN.Compact (U.UZeros, z w))
        ch (fval ch 0.);
      check_load (name "zero bytes")
        (emb (AN.Array_node (zero_bytes, Mint8unsigned)))
        ch (fval ch 0.);
      check_load
        (name "an integer 0 of its width")
        (emb (AN.Single_node (inner 0, if w = 4 then Mint32 else Mint64)))
        ch (fval ch 0.);
      check_load
        (name "integer zeros at a narrower chunk")
        (emb
           (AN.Array_node (List.init (w / 2) (fun _ -> inner 0), Mint16unsigned)))
        ch (fval ch 0.);
      check_load
        (name "a non-zero byte among zeros")
        (emb
           (AN.Array_node
              ( List.mapi (fun k b -> if k = 2 then inner 1 else b) zero_bytes,
                Mint8unsigned )))
        ch VNull;
      check_load
        (name "pieces of a pointer")
        (emb
           (AN.Array_node (List.init w (fun k -> piece 2 0 k), Mint8unsigned)))
        ch VNull;
      check_load
        (name "a run of undefined")
        (CN.Compact (U.UUndef, z w))
        ch VNull;
      check_load
        (name "an undefined byte among zero bytes")
        (emb
           (AN.Array_node
              ( List.mapi (fun k b -> if k = 2 then undef else b) zero_bytes,
                Mint8unsigned )))
        ch VNull;
      check_load
        (name "a float at the other chunk")
        (emb (AN.Single_node (U.Float 0., other ch)))
        ch VNull)
    [ f32; f64 ];
  check_load "float load at float64: a whole pointer"
    (emb (AN.Single_node (piece 2 0 0, Mint64)))
    f64 VNull;
  (* the same through the memory's step: zero bytes however they were stored *)
  let check_last name acts expected =
    match run acts with
    | Some r, _, _ -> check_outs name (V.Cout_ok, [ expected ]) r
    | None, _, _ -> check name false ~show:(fun () -> "  no step")
  in
  let alloc8 = (SM.alloc, [ V.VInt (z 8) ]) in
  let st p o ch v = (SM.store, [ ptr p o; v; vs ch ]) in
  let ld o ch = (SM.load, [ ptr 1 o; vs ch ]) in
  let zero = V.VInt (z 0) in
  check_last "float run: four zero bytes stored singly, read at float32"
    [
      alloc8;
      st 1 0 "int8unsigned" zero;
      st 1 1 "int8unsigned" zero;
      st 1 2 "int8signed" zero;
      st 1 3 "int8unsigned" zero;
      ld 0 "float32";
    ]
    (VSingle 0.);
  check_last "float run: an int 0 and two shorts 0, read at float64"
    [
      alloc8;
      st 1 0 "int32" zero;
      st 1 4 "int16unsigned" zero;
      st 1 6 "int16signed" zero;
      ld 0 "float64";
    ]
    (VFloat 0.);
  check_last "float run: a long 0, read at float64"
    [ alloc8; st 1 0 "int64" zero; ld 0 "float64" ]
    (VFloat 0.);
  check_last "float run: an int 0 moved in, read at float32"
    [
      alloc8;
      alloc8;
      st 2 4 "int32" zero;
      (SM.move, [ ptr 1 0; ptr 2 4; V.VInt (z 4) ]);
      ld 0 "float32";
    ]
    (VSingle 0.);
  check_last "float run: a 1 among zero bytes, read at float32"
    [
      alloc8;
      st 1 0 "int32" zero;
      st 1 2 "int8unsigned" (VInt (z 1));
      ld 0 "float32";
    ]
    VNull;
  check_last "float run: three zero bytes beside an undefined one, at float32"
    [
      alloc8;
      st 1 0 "int8unsigned" zero;
      st 1 1 "int8unsigned" zero;
      st 1 2 "int8unsigned" zero;
      ld 0 "float32";
    ]
    VNull;
  check_last "float run: a pointer, read at float64"
    [ alloc8; alloc8; st 1 0 "int64" (ptr 2 0); ld 0 "float64" ]
    VNull;
  check_last "float run: two floats at float32, read at float64"
    [
      alloc8;
      st 1 0 "float32" (VSingle 0.);
      st 1 4 "float32" (VSingle 0.);
      ld 0 "float64";
    ]
    VNull;
  check_last "float run: a float at float64, read back"
    [ alloc8; st 1 0 "float64" (VFloat 2.5); ld 0 "float64" ]
    (VFloat 2.5);
  check_last "float run: a float at float32 beside an int, read back"
    [
      alloc8;
      st 1 0 "float32" (VSingle 2.5);
      st 1 4 "int32" (VInt (z 7));
      ld 0 "float32";
    ]
    (VSingle 2.5);
  check_last "float run: two floats at float32, the second read back"
    [
      alloc8;
      st 1 0 "float32" (VSingle 1.5);
      st 1 4 "float32" (VSingle 2.5);
      ld 4 "float32";
    ]
    (VSingle 2.5);
  (* the bytes of a float: the float again where they are all of it, in order *)
  List.iter
    (fun ch ->
      let w = NodeConfig.chunk_size ch in
      let name s = Fmt.str "float bytes at %a: %s" Chunk.pp ch s in
      let whole f = AN.Single_node (U.Float f, ch) in
      let halves f1 f2 =
        AN.arr_merge
          (AN.arr_slice (whole f1) 0 (w / 2))
          (AN.arr_slice (whole f2) (w / 2) (w / 2))
      in
      check_bool
        (name "cut anywhere and merged, the float")
        true
        (List.for_all
           (fun f ->
             List.for_all
               (fun k ->
                 match AN.arr_split (whole f) (k + 1) with
                 | Some (a, b) -> AN.equal_node (AN.arr_merge a b) (whole f)
                 | None -> false)
               (List.init (w - 1) Fun.id))
           [ 2.5; 0.; -0.; nan; infinity ]);
      check_load
        (name "two halves of one float")
        (emb (halves 2.5 2.5))
        ch (fval ch 2.5);
      check_load (name "halves of two") (emb (halves 2.5 3.5)) ch VNull;
      check_load
        (name "halves of 0.0 and -0.0")
        (emb (halves 0. (-0.)))
        ch VNull;
      check_load
        (name "the halves in the wrong order")
        (emb
           (AN.arr_merge
              (AN.arr_slice (whole 2.5) (w / 2) (w / 2))
              (AN.arr_slice (whole 2.5) 0 (w / 2))))
        ch VNull;
      check_load
        (name "bytes of 0.0 beside zero bytes")
        (emb
           (AN.arr_merge
              (AN.arr_slice (whole 0.) 0 (w / 2))
              (AN.Array_node
                 (List.init (w / 2) (fun _ -> inner 0), Mint8unsigned))))
        ch VNull;
      check_load
        (name "at the integer chunk of its width")
        (emb (whole 0.))
        (if w = 4 then Mint32 else Mint64)
        VNull;
      check_load (name "one byte")
        (emb (AN.arr_slice (whole 2.5) 1 1))
        Mint8unsigned VNull;
      check_bool
        (name "a cut inside an array's element, merged, reads each element")
        true
        (let run =
           AN.Array_node ([ U.Float 1.5; U.Float 2.5; U.Float 3.5 ], ch)
         in
         let cut =
           AN.arr_merge
             (AN.arr_slice run 0 (w + 1))
             (AN.arr_slice run (w + 1) ((2 * w) - 1))
         in
         List.for_all2
           (fun k f ->
             CN.node_load (emb (AN.arr_slice cut (k * w) w)) ch
             = Some (fval ch f))
           [ 0; 1; 2 ] [ 1.5; 2.5; 3.5 ]))
    [ f32; f64 ];
  check_last "float run: a double moved in two pieces, read at float64"
    [
      alloc8;
      alloc8;
      st 2 0 "float64" (VFloat 2.5);
      st 1 0 "float64" (VFloat 1.5);
      (SM.move, [ ptr 1 0; ptr 2 0; V.VInt (z 3) ]);
      (SM.move, [ ptr 1 3; ptr 2 3; V.VInt (z 5) ]);
      ld 0 "float64";
    ]
    (VFloat 2.5);
  check_last "float run: a double with one piece of another in it"
    [
      alloc8;
      alloc8;
      st 2 0 "float64" (VFloat 2.5);
      st 1 0 "float64" (VFloat 1.5);
      (SM.move, [ ptr 1 0; ptr 2 0; V.VInt (z 3) ]);
      ld 0 "float64";
    ]
    VNull

(* ------------------------------------------------------------------ *)
(* A branch's node, read without computing it                        *)
(* ------------------------------------------------------------------ *)

(* Each kind of node a child can hold: the unit, partial ownership, runs of
   either member, an array, a branch whose node is not yet computed, and a
   branch kept above a cut run. Built afresh for each question, so that the
   suspended node is still suspended when it is asked about. *)
let node_samples () =
  [
    leaf not_owned 0 2;
    branch partly 0 2 (leaf not_owned 0 1) (leaf (und 1) 1 2);
    leaf (und 2) 0 2;
    leaf (Owned (CN.Compact (U.UZeros, z 2))) 0 2;
    leaf (bytes [ 1; 2 ]) 0 2;
    ST.of_children_s (leaf (bytes [ 1 ]) 0 1) (leaf (und 1) 1 2);
    ST.with_children (leaf (und 2) 0 2) (leaf (und 1) 0 1) (leaf (und 1) 1 2);
  ]

let lazy_node_checks () =
  let n = List.length (node_samples ()) in
  let pairs =
    List.concat_map
      (fun i -> List.init n (fun j -> (i, j)))
      (List.init n Fun.id)
  in
  check_bool "lazy node: a fresh merge of two owned arrays is not computed"
    false
    (match List.nth (node_samples ()) 5 with
    | ST.Branch (nd, _, _, _, _) -> Lazy.is_val nd
    | ST.Leaf _ -> true);
  check_bool "lazy node: of_children_s's fold test is folds (merged l r)" true
    (List.for_all
       (fun (i, j) ->
         let l = List.nth (node_samples ()) i in
         let r = List.nth (node_samples ()) j in
         let asked = ST.merge_folds l r in
         Bool.equal asked (folds (ST.merged l r)))
       pairs);
  check_bool "lazy node: merged_s is merged" true
    (List.for_all
       (fun (i, j) ->
         let l = List.nth (node_samples ()) i in
         let r = List.nth (node_samples ()) j in
         let held = ST.merged_s l r in
         equal_tnode (Lazy.force held) (ST.merged l r))
       pairs);
  check_bool "lazy node: owned_tree and tree_is_unit read the node's answer"
    true
    (List.for_all
       (fun i ->
         let t = List.nth (node_samples ()) i in
         let o = ST.owned_tree t and u = ST.tree_is_unit t in
         Bool.equal o (ST.owned (ST.content t))
         && Bool.equal u (ST.is_unit (ST.content t)))
       (List.init n Fun.id))

let () =
  shaped_tree_checks ();
  shaped_memory_checks ();
  ptr_array_checks ();
  rocq_runs ();
  float_checks ();
  lazy_node_checks ();
  Fmt.pr "%d checks, %d failures@." !checks !failures;
  if !failures > 0 then exit 1
