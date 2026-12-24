(* The four moves of the concrete half, on windows of a block's tree. The first
   part has the examples of the Rocq (bot_theories/Stacks/Cheri/
   CheriMoveEntryChecks.v, CheriRefusalsChecks.v and CheriMoveChecks.v) under
   their names, at the Rocq's width of 16. The second takes windows of random
   blocks and compares what is pasted, and what is refused, with a rule read off
   the bytes.

   [whole_kept] is about the canonical window in the Rocq, and runs here on the
   one that is pasted. The examples of the symbolic half are in windows.ml. *)

open Cse_concrete.Val
open Both
open Conc.CapValue
open Conc.CheriMemory
module T = ShapedTree
module Entry = Conc.CheriMoveEntry
module Refusals = Conc.CheriRefusals

let z = Z.of_int

(* {1 Windows} *)

let cap : capability =
  {
    tag = true;
    ptr = (key "7", z 32);
    base = Z.zero;
    length = z 64;
    load = true;
    cap_load = true;
    store = true;
    cap_store = true;
    cap_store_local = false;
    global = true;
  }

let cap_local = { cap with global = false }
let cap_untagged = untag cap_local
let leaf n lo hi = T.Leaf (Owned n, z lo, z hi)

(* values one after the other, each at the chunk [ch] *)
let array ch vs lo =
  leaf
    (FromArray (T.CN.AN.values_node vs ch))
    lo
    (lo + (Cse_concrete.NodeConfig.chunk_size ch * List.length vs))

let piece v : UndefinedSingle.value = Inner (Piece v)
let whole c = piece (fragment Z.zero c)

let capabilities cs =
  array Cheri_gil_lib.CheriConfig.cap_chunk (List.map whole cs)

let fragments c is =
  array Chunk.Mint8unsigned (List.map (fun i -> piece (fragment (z i) c)) is)

let seq from n = List.init n (fun i -> from + i)

(* the bytes [i, i + n) of two capabilities in one array, at [lo] *)
let cut_out i n lo =
  match capabilities [ cap; cap ] 0 with
  | T.Leaf (Owned (FromArray a), _, _) ->
      leaf (FromArray (T.CN.AN.arr_slice a i n)) lo (lo + n)
  | _ -> assert false

let zeros lo hi = leaf (Compact (UZeros, z (hi - lo))) lo hi

let rec leaves = function
  | T.Leaf (n, lo, hi) -> [ (n, Z.to_int lo, Z.to_int hi) ]
  | T.Branch (_, _, _, l, r) -> leaves l @ leaves r

(* the bit of the byte at [k], if it is one of a capability *)
let tag_at w k =
  match List.nth_opt (T.leaf_cells w) (k - Z.to_int (T.range_lo w)) with
  | Some (Some (T.CN.S.CInner (CFrag v))) ->
      Option.map (fun (_, c) -> c.tag) (fragment_of v)
  | _ -> None

let with_tags w = List.map (fun (_, lo, hi) -> (lo, hi, tag_at w lo)) (leaves w)
let pasted keep lo w = Entry.pasted ~keep (z lo) w
let on = Some true
let off = Some false

(* Each branch holds the merge of its children, and one that is not yet computed
   is an array. The children come first: the merge computes their nodes. *)
let rec well_formed t =
  match t with
  | T.Leaf (Owned n, lo, hi) -> Z.equal (T.CN.node_width n) (Z.sub hi lo)
  | T.Leaf (NotOwned _, lo, hi) -> Z.lt lo hi
  | T.Branch (n, lo, hi, l, r) ->
      let shape = T.fold_shape t in
      well_formed l && well_formed r
      && shape = T.shape_of_tnode (Lazy.force n)
      && T.TN.equal_tnode (Lazy.force n) (T.merged l r)
      && Z.equal lo (T.range_lo l)
      && Z.equal (T.range_hi l) (T.range_lo r)
      && Z.equal hi (T.range_hi r)

(* {1 CheriMoveEntryChecks.v} *)

(* The end of a capability, a whole one at 32, and the start of a third *)
let three =
  Entry.join (cut_out 8 8 24) (Entry.join (cut_out 0 16 32) (cut_out 0 8 48))

let pastes name keep lo w expected =
  let w' = pasted keep lo w in
  check name (with_tags w' = expected);
  check (name ^ ", well formed") (well_formed w')

let () =
  let tags w = List.map (tag_at w) [ 24; 31; 32; 47; 48; 55 ] in
  let whole_kept name w expected =
    check ("whole_kept, " ^ name) (tags w = expected)
  in
  whole_kept "read" three [ on; on; on; on; on; on ];
  whole_kept "at 40" (pasted true 40 three) [ off; off; on; on; off; off ];
  whole_kept "at 44" (pasted true 44 three) [ off; off; off; off; off; off ];
  whole_kept "cleared" (pasted false 40 three) [ off; off; off; off; off; off ];
  pastes "pasted_leaves, at 40" true 40 three
    [ (24, 32, off); (32, 48, on); (48, 56, off) ];
  pastes "pasted_leaves, at 44" true 44 three
    [ (24, 32, off); (32, 48, off); (48, 56, off) ];
  pastes "pasted_leaves, cleared" false 40 three
    [ (24, 32, off); (32, 48, off); (48, 56, off) ];
  let pair = cut_out 8 24 24 in
  check "pasted_cut, read" (with_tags pair = [ (24, 48, on) ]);
  pastes "pasted_cut, at 40" true 40 pair [ (24, 32, off); (32, 48, on) ];
  pastes "pasted_cut, at 44" true 44 pair [ (24, 48, off) ];
  let runs =
    Entry.join (zeros 24 40) (Entry.join (zeros 40 48) (cut_out 0 16 48))
  in
  check "pasted_folds, read"
    (with_tags runs = [ (24, 40, None); (40, 48, None); (48, 64, on) ]);
  pastes "pasted_folds, at 40" true 40 runs
    [ (24, 32, None); (32, 48, None); (48, 64, on) ];
  pastes "pasted_folds, at 44" true 44 runs
    [ (24, 40, None); (40, 48, None); (48, 64, off) ];
  (* two runs under one branch: its node is their run, and is known to be one *)
  let under =
    Entry.join (Entry.join (zeros 24 40) (zeros 40 48)) (cut_out 0 16 48)
  in
  pastes "pasted_folds, two runs beside a capability" false 44 under
    [ (24, 40, None); (40, 48, None); (48, 64, off) ];
  (* a window that holds no byte of a capability is pasted as it is *)
  let plain = Entry.join (zeros 24 40) (zeros 40 48) in
  check "a plain window" (pasted false 44 plain == plain)

(* {1 CheriRefusalsChecks.v} *)

let answers lo w =
  let says ask = Refusals.window_says ask (z lo) w in
  (says Refusals.asks_tag, says Refusals.asks_local)

let () =
  List.iter
    (fun (name, lo, w, expected) -> check name (answers lo w = expected))
    [
      ("global_one", 48, capabilities [ cap ] 32, (true, false));
      ("local_one", 48, capabilities [ cap_local ] 32, (true, true));
      ("untagged_one", 48, capabilities [ cap_untagged ] 32, (false, false));
      ("ends_differ", 52, capabilities [ cap_local ] 32, (false, false));
      ("out_of_place", 52, capabilities [ cap_local ] 36, (false, false));
      ("global_and_local", 64, capabilities [ cap; cap_local ] 32, (true, true));
      ("global_twice", 64, capabilities [ cap; cap ] 32, (true, false));
      ( "untagged_beside_global",
        64,
        Entry.join (capabilities [ cap_untagged ] 32) (capabilities [ cap ] 48),
        (true, false) );
      ("all_fragments", 48, fragments cap_local (seq 0 16) 32, (true, true));
      ( "fragments_in_two",
        48,
        Entry.join
          (fragments cap_local (seq 0 5) 32)
          (fragments cap_local (seq 5 11) 37),
        (true, true) );
      ( "fragment_twice",
        48,
        fragments cap_local (1 :: seq 1 15) 32,
        (false, false) );
      ("part_of_place", 32, fragments cap_local (seq 0 15) 32, (false, false));
    ]

(* {1 CheriMoveChecks.v} *)

module SM = ShapedMemory

(* one block of 96 bytes at [level] with [c] at 32 *)
let memory level c =
  let block = T.cmm_init [ VInt (z 96) ] |> Option.get in
  let args = [ VNat (z 32); VCap c; VString "cap16" ] in
  match T.step block Mutate args with
  | Some (Cout_ok, block, []) ->
      let entry = SM.Free.SL (Some level, block) in
      { empty with conc = SM.Map.insert (key "1") entry empty.conc }
  | _ -> assert false

let move ?(level = 3) c tags dst =
  let at o = VPtr ("1", z o) in
  let st = memory level c in
  conc_step st (Below (Move tags)) [ at dst; at 32; VInt (z 16) ]

let moves name ?level c tags dst expected =
  let _, answer = move ?level c tags dst in
  if not (equal_answer answer expected) then
    Fmt.pr "     %a, not %a@." pp_answer answer pp_answer expected;
  check name (equal_answer answer expected)

let store_error outs =
  Failed_below
    ([ VString "move: store"; VLoc "1"; VNat (z 48); VNat (z 16) ] @ outs)

let () =
  let passes = Answers [] in
  let refused = store_error [ VString "PermitStoreCapViolation" ] in
  let refused_local = store_error [ VString "PermitStoreLocalCapViolation" ] in
  moves "refuse_global" cap Refuse 48 refused;
  moves "refuse_not_global" cap_local Refuse 48 refused;
  moves "refuse_untagged" cap_untagged Refuse 48 passes;
  moves "refuse_misplaced" cap_local Refuse 52 passes;
  moves "refuse_local_global" cap Refuse_local 48 passes;
  moves "refuse_local_not_global" cap_local Refuse_local 48 refused_local;
  moves "refuse_local_untagged" cap_untagged Refuse_local 48 passes;
  moves "refuse_local_misplaced" cap_local Refuse_local 52 passes;
  moves "clear_passes" cap_local Clear 48 passes;
  moves "keep_passes" cap_local Keep 48 passes;
  moves "level_before_refusal" ~level:1 cap Refuse 48 (store_error []);
  (* and what the destination holds after each that passes *)
  let holds name c tags dst expected =
    let conc, _ = move c tags dst in
    let load = [ VPtr ("1", z dst); VString "cap16" ] in
    let _, answer = conc_step { empty with conc } (Below Load) load in
    check name (equal_answer answer (Answers [ expected ]))
  in
  let on_blocks c = Both.on_blocks number (VCap c) in
  holds "keep_passes, held" cap_local Keep 48 (on_blocks cap_local);
  holds "clear_passes, held" cap_local Clear 48 (on_blocks cap_untagged);
  holds "refuse_untagged, held" cap_untagged Refuse 48 (on_blocks cap_untagged);
  holds "refuse_local_global, held" cap Refuse_local 48 (on_blocks cap)

(* {1 Windows of random blocks} *)

let size = 96
let pick xs = List.nth xs (Random.int (List.length xs))
let caps = [ cap; cap_local; cap_untagged; { cap with ptr = (key "8", z 1) } ]

(* a store to the block, or a move inside it *)
let change block =
  let act name o v ch =
    match T.step block Mutate [ VNat (z o); v; VString ch ] with
    | Some (_, block, _) -> block
    | None -> Fmt.failwith "%s at %d" name o
  in
  match Random.int 8 with
  | 0 | 1 | 2 -> act "capability" (16 * Random.int 6) (VCap (pick caps)) "cap16"
  | 3 -> act "integer" (Random.int size) (VInt (z (Random.int 3))) "int32"
  | 4 -> act "byte" (Random.int size) (VInt (z (Random.int 3))) "int8unsigned"
  | 5 ->
      (* a tagged byte lies in its place, any other anywhere *)
      let o = Random.int size in
      let c = pick caps in
      let i = if c.tag then o mod 16 else Random.int 16 in
      act "fragment" o (fragment (z i) c) "int8unsigned"
  | _ -> (
      let n = 1 + Random.int 40 in
      let src = Random.int (size - n + 1) and dst = Random.int (size - n + 1) in
      match T.load_subtree_step block (z src) (z (src + n)) with
      | Some (Cout_ok, Some w) ->
          let keep = Random.bool () in
          snd (T.store_subtree_step block (z dst) (pasted keep dst w))
      | _ -> Fmt.failwith "window [%d, %d)" src (src + n))

let cell_fragment : T.CN.cell option -> (Z.t * capability) option = function
  | Some (CInner (CFrag v)) -> fragment_of v
  | _ -> None

let () =
  Random.init 20261224;
  let kept = ref 0 and cleared = ref 0 and refused = ref 0 in
  for run = 1 to 3000 do
    let rec grow n block =
      if n = 0 then block else grow (n - 1) (change block)
    in
    let block =
      grow (1 + Random.int 12) (Option.get (T.cmm_init [ VInt (z size) ]))
    in
    let lo, least =
      if Random.bool () then (16 * Random.int 6, 16) else (Random.int size, 1)
    in
    let hi = lo + least + Random.int (size - lo - least + 1) in
    let dst = if Random.bool () then 16 * Random.int 6 else Random.int size in
    let dst = if Random.bool () then dst + (lo mod 16) else dst in
    match T.load_subtree_step block (z lo) (z hi) with
    | Some (Cout_ok, Some w) ->
        let cells = T.leaf_cells w in
        let same_ends = dst mod 16 = lo mod 16 in
        (* the place of the byte at [k] is whole in the window *)
        let whole k = k - (k mod 16) >= lo && k - (k mod 16) + 16 <= hi in
        let expected keep k cell : T.CN.cell option =
          match cell_fragment cell with
          | Some (i, c) when c.tag ->
              if keep && same_ends && whole k then (
                incr kept;
                cell)
              else (
                incr cleared;
                Some (CInner (CFrag (fragment i (untag c)))))
          | _ -> cell
        in
        List.iter
          (fun keep ->
            let w' = pasted keep dst w in
            let name = Fmt.str "random %d, keep %b" run keep in
            check name
              (List.equal
                 (Option.equal T.CN.equal_cell)
                 (T.leaf_cells w')
                 (List.mapi (fun i -> expected keep (lo + i)) cells));
            check (name ^ ", well formed") (well_formed w');
            check (name ^ ", range")
              (Z.equal (T.range_lo w') (z lo) && Z.equal (T.range_hi w') (z hi)))
          [ true; false ];
        (* a place with the sixteen bytes of one capability, in their order *)
        let held ask p =
          p mod 16 = 0
          && whole p
          &&
          let bytes =
            List.init 16 (fun i -> cell_fragment (List.nth cells (p - lo + i)))
          in
          match List.hd bytes with
          | Some (_, c) ->
              ask c
              && List.for_all Fun.id
                   (List.mapi
                      (fun i b ->
                        match b with
                        | Some (j, c') ->
                            Z.equal j (z i) && equal (VCap c) (VCap c')
                        | None -> false)
                      bytes)
          | None -> false
        in
        let any ask = same_ends && List.exists (held ask) (seq lo (hi - lo)) in
        let expected =
          (any (fun c -> c.tag), any (fun c -> c.tag && not c.global))
        in
        if fst expected then incr refused;
        check (Fmt.str "random %d, refused" run) (answers dst w = expected)
    | _ -> check (Fmt.str "random %d, read" run) false
  done;
  (* the sample is of use only with many of each *)
  check "random, enough" (!kept > 1000 && !cleared > 1000 && !refused > 200);
  Fmt.pr "moves: %d bits kept, %d cleared, %d windows refused@." !kept !cleared
    !refused

let () = finish "moves"
