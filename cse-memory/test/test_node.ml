(* Checks of the CSE port's node layer, run against Gillian's solver.

   Most checks are the compiled checks of the CSE Rocq development
   (bot_theories/Stacks/CompCert/PtrArrayChecks.v, bot_theories/CellsChecks.v)
   at the CompCert configuration, restated over Gillian values; each names the
   check it restates. A check that fails prints FAIL and the program exits
   with 1. *)

open Gil_syntax
open Monadic
module C = Cse_memory.Cse_states
module N = C.PointerNode
module A = C.ByteArith
module P = C.FragmentSingle.Pointer
module Sigs = C.Sigs
module Chunk = Cse_memory.Chunk
module SV = Cse_memory.SVal

(* the node layer satisfies the interface the tree is written against *)
module _ : Sigs.NODE = N

let failures = ref 0
let passes = ref 0

let check name b =
  if b then incr passes
  else (
    incr failures;
    Fmt.pr "FAIL %s@." name)

let pc_of ?(types = []) facts =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, t) -> Engine.Type_env.update gamma x t) types;
  Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()

let run ?types ?(facts = []) d = Delayed.resolve ~curr_pc:(pc_of ?types facts) d
let values bs = List.map Branch.value bs

(* every branch of [d] entails [goal v] for its value [v] *)
let all_entail ?types ?facts d goal =
  let bs =
    run ?types ?facts (Delayed.bind d (fun v -> Delayed.entails [] (goal v)))
  in
  bs <> [] && List.for_all Branch.value bs

let pp_res pp_ok = Fmt.(result ~ok:pp_ok ~error:string)

let dump name pp bs =
  Fmt.pr "  %s: %d branch(es)@." name (List.length bs);
  List.iter (fun b -> Fmt.pr "    %a@." (Branch.pp pp) b) bs

let i = Expr.int
let iz = Expr.int_z
let lv x = Expr.LVar x
let loc = Expr.Lit (Loc "$l_b")
let ptr o = Expr.EList [ loc; i o ]
let tint e = Expr.EList [ Expr.string "int"; e ]
let tlong e = Expr.EList [ Expr.string "long"; e ]
let undef = Expr.Lit Undefined
let ints = [ ("#edk", Type.ListType) ]
let ( == ) = Expr.Infix.( == )

let ok1 = function
  | [ Ok v ] -> Some v
  | _ -> None

let is_error = function
  | Error _ -> true
  | Ok _ -> false

let int8u = Chunk.Mint8unsigned
let int8s = Chunk.Mint8signed
let int16s = Chunk.Mint16signed
let int16u = Chunk.Mint16unsigned
let int32 = Chunk.Mint32
let int64 = Chunk.Mint64

(* ------------------------------------------------------------------ *)
(* Pure arithmetic: wraps and bytes                                   *)
(* ------------------------------------------------------------------ *)

let () =
  let w ch z = A.wrap ch (iz (Z.of_string z)) in
  check "wrap int8s 300 = 44" (w int8s "300" = i 44);
  check "wrap int8s 128 = -128" (w int8s "128" = i (-128));
  check "wrap int8u -1 = 255" (w int8u "-1" = i 255);
  check "wrap int32 2^31 = -2^31"
    (w int32 "2147483648" = iz (Z.of_string "-2147483648"));
  check "wrap int16u 65537 = 1" (w int16u "65537" = i 1);
  check "wrap int64 2^63 = -2^63"
    (w int64 "9223372036854775808" = iz (Z.of_string "-9223372036854775808"));
  check "bytes int16 -2 = [254; 255] (little-endian)"
    (A.bytes_of_int (i (-2)) int16s = [ i 254; i 255 ]);
  check "bytes int32 0x01020304"
    (A.bytes_of_int (i 0x01020304) int32 = [ i 4; i 3; i 2; i 1 ]);
  check "int16s of [254; 255] = -2"
    (A.int_of_bytes [ i 254; i 255 ] int16s = i (-2));
  check "int16u of [254; 255] = 65534"
    (A.int_of_bytes [ i 254; i 255 ] int16u = i 65534);
  A.big_endian := true;
  check "big-endian bytes int16 0x0102 = [1; 2]"
    (A.bytes_of_int (i 0x0102) int16s = [ i 1; i 2 ]);
  check "big-endian int16 of [1; 2] = 258"
    (A.int_of_bytes [ i 1; i 2 ] int16s = i 258);
  A.big_endian := false

(* Gillian's reducer folds IMod on literals by truncation; the forms
   ByteArith writes mean the same under truncation and rounding down. *)
let () =
  let red e = Engine.Reduction.reduce_lexpr e in
  let minus2 = Expr.BinOp (i (-2), IPlus, lv "#z") in
  let facts = [ lv "#z" == i 0 ] in
  check "reducer: plain IMod of -2 by 256 truncates to -2"
    (red (Expr.BinOp (i (-2), IMod, i 256)) = i (-2));
  check "reducer: ByteArith.fmod of -2 by 256 is 254"
    (red (A.fmod (Expr.BinOp (i (-2), IPlus, i 0)) (Z.of_int 256)) = i 254);
  check "solver: byte 0 of -2 is 254"
    (all_entail ~facts
       (Delayed.return (A.byte_of minus2 0))
       (fun b -> b == i 254));
  check "solver: byte 1 of -2 is 255"
    (all_entail ~facts
       (Delayed.return (A.byte_of minus2 1))
       (fun b -> b == i 255));
  check "solver: wrap int8s of -2 + 256 is -2"
    (all_entail ~facts
       (Delayed.return (A.wrap int8s (Expr.BinOp (minus2, IPlus, i 256))))
       (fun v -> v == i (-2)))

(* ------------------------------------------------------------------ *)
(* Concretely: PtrArrayChecks.v, section Concrete                      *)
(* ------------------------------------------------------------------ *)

let store ch v = ok1 (values (run (N.store ~chunk:ch v)))
let ptr_node = N.Single { chunk = int64; value = SV.Sptr ("$l_b", i 3) }
let int_node = N.Single { chunk = int64; value = SV.SVlong (i 5) }

let () =
  check "store_ptr (PtrArrayChecks.v:51)"
    (store Chunk.Mptr (ptr 3) = Some ptr_node);
  check "store_int (:54)" (store int64 (tlong (i 5)) = Some int_node);
  check "store of a pointer at int32 is undefined"
    (store int32 (ptr 3) = Some N.Undef);
  check "store of undefined is undefined" (store int32 undef = Some N.Undef);
  check "store of a long at int32 keeps the integer"
    (store int32 (tlong (i 1))
    = Some (N.Single { chunk = int32; value = SV.SVint (i 1) }));
  let merged =
    values
      (run
         (N.merge ~left:ptr_node ~lo:(i 0) ~mid:(i 8) ~right:int_node ~hi:(i 16)))
  in
  let ptr_int =
    N.Array
      {
        chunk = int64;
        values = Expr.EList [ ptr 3; i 5 ];
        ranged = false;
        defined = false;
      }
  in
  check "merge_ptr_int (:75)" (merged = [ ptr_int ]);
  check "merge_ptr_int_array (:85)"
    (N.assertions ptr_int ~lo:(i 0) ~hi:(i 16)
    = [
        ( i 0,
          Sigs.Array,
          [ i 2; Expr.string "int64" ],
          [ Expr.EList [ ptr 3; i 5 ] ] );
      ]);
  check "split_ptr_int_8 (:123)"
    (values (run (N.split ptr_int ~lo:(i 0) ~hi:(i 16) ~at:(i 8)))
    = [ Ok (ptr_node, int_node) ]);
  let load n ch w = values (run (N.load n ~lo:(i 0) ~hi:(i w) ~chunk:ch)) in
  check "load_ptr (:142)" (load ptr_node int64 8 = [ Ok (ptr 3) ]);
  check "load_int (:154)" (load int_node int64 8 = [ Ok (tlong (i 5)) ]);
  (* a cut inside the pointer: a slice of it on each side, whose cells are the
     fragment arrays' of split_ptr_3 (:185) *)
  let frag k = Expr.EList [ loc; i ((3 * 8) + k) ] in
  let frags a b =
    N.Array
      {
        chunk = int8u;
        values = Expr.EList (List.init (b - a) (fun k -> frag (a + k)));
        ranged = false;
        defined = false;
      }
  in
  let cells n w = values (run (N.cells n ~w:(i w) w)) in
  (match values (run (N.split ptr_node ~lo:(i 0) ~hi:(i 8) ~at:(i 3))) with
  | [ Ok (left, right) ] ->
      check "a cut inside a pointer: two slices of it"
        (left = N.slice ptr_node ~from:0 ~len:3
        && right = N.slice ptr_node ~from:3 ~len:5);
      check "split_ptr_3 (:185): the cells"
        (cells left 3 = cells (frags 0 3) 3
        && cells right 5 = cells (frags 3 8) 5)
  | _ -> check "a cut inside a pointer" false);
  (* one fragment reads undefined at the byte chunk (frag_array_load, :196) *)
  check "a fragment loads undefined (frag_array_load, :196)"
    (values
       (run
          (N.load
             (N.Array
                {
                  chunk = int8u;
                  values = Expr.EList [ frag 0 ];
                  ranged = false;
                  defined = false;
                })
             ~lo:(i 0) ~hi:(i 1) ~chunk:int8u))
    = [ Ok undef ]);
  (* rejoined, the fragments read back as the pointer (rejoin_ptr, :207) *)
  let rejoined =
    values
      (run
         (N.merge ~left:(frags 0 3) ~lo:(i 0) ~mid:(i 3) ~right:(frags 3 8)
            ~hi:(i 8)))
  in
  check "rejoin_ptr (:207): one byte array" (rejoined = [ frags 0 8 ]);
  check "rejoin_ptr (:207): loads the pointer"
    (load (frags 0 8) int64 8 = [ Ok (ptr 3) ]);
  check "rejoin_ptr (:207): consumed as single(int64)"
    (values
       (run
          (N.consume Single (frags 0 8) ~lo:(i 0) ~hi:(i 8)
             ~ins:[ Expr.string "int64" ]))
    = [ Ok [ ptr 3 ] ]);
  check "fragments out of order load undefined"
    (load
       (N.Array
          {
            chunk = int8u;
            values =
              Expr.EList
                [
                  frag 1; frag 0; frag 2; frag 3; frag 4; frag 5; frag 6; frag 7;
                ];
            ranged = false;
            defined = false;
          })
       int64 8
    = [ Ok undef ])

(* ------------------------------------------------------------------ *)
(* Symbolically: PtrArrayChecks.v, sections from :220                  *)
(* ------------------------------------------------------------------ *)

let edk = lv "#edk"
let slo = lv "#lo"
let s n = Expr.Infix.(slo + i n)
let i64 = Expr.string "int64"

let () =
  (* produce_fixed (:241) *)
  let bs =
    run ~types:ints (N.produce Array ~lo:slo ~ins:[ i 2; i64 ] ~outs:[ edk ])
  in
  let fixed =
    N.Array { chunk = int64; values = edk; ranged = false; defined = false }
  in
  check "produce_fixed (:241): leaf and end" (values bs = [ (fixed, s 16) ]);
  check
    "produce_fixed (:241): the length (the per-element kind is read per branch)"
    (all_entail ~types:ints
       (N.produce Array ~lo:slo ~ins:[ i 2; i64 ] ~outs:[ edk ])
       (fun _ -> Expr.list_length edk == i 2));
  if Sys.getenv_opt "CSE_TEST_DEBUG" <> None then
    dump "produce int32"
      Fmt.(pair ~sep:comma N.pp Expr.pp)
      (run ~types:ints
         (N.produce Array ~lo:slo
            ~ins:[ i 2; Expr.string "int32" ]
            ~outs:[ edk ]));
  (* Where a list's length is known, Gillian's entailment check does not
     prove a type fact about one of its elements even when the fact is in the
     path condition (gillian_findings.ml, finding 3), so the learned set is
     read directly, in the form [Pc.extend] stores a type equality about a
     non-variable *)
  let elements_typed cls =
    match
      run ~types:ints
        (N.produce Array ~lo:slo
           ~ins:([ i 2; Expr.string "int32" ] @ cls)
           ~outs:[ edk ])
    with
    | [ b ] ->
        let l = Branch.learned b in
        let ty k =
          Expr.BinOp
            (Expr.type_ IntType, Equal, Expr.typeof (Expr.list_nth edk k))
        in
        Some (Expr.Set.mem (ty 0) l && Expr.Set.mem (ty 1) l)
    | _ -> None
  in
  check "produce at int32: no element typed, since an element may be undefined"
    (elements_typed [] = Some false);
  check "produce at int32 in the class {{ \"int\" }}: each element an integer"
    (elements_typed [ N.defined_class_expr ] = Some true);
  (* consume_fixed (:263) *)
  check "consume_fixed (:263)"
    (values
       (run ~types:ints
          (N.consume Array fixed ~lo:slo ~hi:(s 16) ~ins:[ i 2; i64 ]))
    = [ Ok [ edk ] ]);
  (* produce/consume at a symbolic count: one untyped list *)
  let k = lv "#k" in
  let hik = Expr.Infix.(slo + (i 8 * k)) in
  let bs =
    run ~types:ints (N.produce Array ~lo:slo ~ins:[ k; i64 ] ~outs:[ edk ])
  in
  check "produce at a symbolic count (produce_kinded, :277): leaf and end"
    (values bs = [ (fixed, hik) ]);
  check "produce at a symbolic count: non-empty and of length k"
    (all_entail ~types:ints
       (N.produce Array ~lo:slo ~ins:[ k; i64 ] ~outs:[ edk ])
       (fun _ -> Expr.Infix.(i 0 < k && Expr.list_length edk == k)));
  check
    "consume at a symbolic count (consume_kinded, :294; array_readings, :604)"
    (values
       (run ~types:ints (N.consume Array fixed ~lo:slo ~hi:hik ~ins:[ k; i64 ]))
    = [ Ok [ edk ] ]);
  (* produce_undef, consume_undef (:324, :332) *)
  let shi = lv "#hi" in
  let bs = run (N.produce Hole ~lo:slo ~ins:[ shi ] ~outs:[]) in
  check "produce_undef (:324)"
    (values bs = [ (N.Undef, shi) ]
    && all_entail (N.produce Hole ~lo:slo ~ins:[ shi ] ~outs:[]) (fun _ ->
           Expr.Infix.(slo < shi)));
  check "consume_undef (:332; undef_readings OX, :565)"
    (values (run (N.consume Hole N.Undef ~lo:slo ~hi:shi ~ins:[ shi ]))
    = [ Ok [] ]);
  (* split_fixed (:362), consume_fixed_elem (:371, OX :755) *)
  let e0 = Expr.list_nth edk 0 and e1 = Expr.list_nth edk 1 in
  let el e =
    N.Array
      {
        chunk = int64;
        values = Expr.EList [ e ];
        ranged = false;
        defined = false;
      }
  in
  check "split_fixed (:362)"
    (values (run ~types:ints (N.split fixed ~lo:slo ~hi:(s 16) ~at:(s 8)))
    = [ Ok (el e0, el e1) ]);
  let reads =
    values
      (run ~types:ints
         (N.consume Single (el e1) ~lo:(s 8) ~hi:(s 16) ~ins:[ i64 ]))
  in
  check
    "consume_fixed_elem (:371): the element as an integer, as a pointer and \
     undefined"
    (List.sort compare reads
    = List.sort compare [ Ok [ tlong e1 ]; Ok [ e1 ]; Ok [ undef ] ]);
  (* split_fixed_sym (:451), consume_fixed_sym (:465): a cut at a symbolic
     offset [o] on an element boundary *)
  let o = lv "#o" in
  let facts =
    Expr.Infix.
      [ slo <= o; o < s 16; slo < o; Expr.BinOp (o - slo, IMod, i 8) == i 0 ]
  in
  let types = ("#o", Type.IntType) :: ("#lo", Type.IntType) :: ints in
  let bs = run ~types ~facts (N.split fixed ~lo:slo ~hi:(s 16) ~at:o) in
  if Sys.getenv_opt "CSE_TEST_DEBUG" <> None then
    dump "split_fixed_sym" (pp_res Fmt.(pair ~sep:comma N.pp N.pp)) bs;
  let j = Expr.BinOp (Expr.Infix.(o - slo), IDiv, i 8) in
  check "split_fixed_sym (:451): one branch, aligned"
    (List.length bs = 1
    && all_entail ~types ~facts
         (N.split fixed ~lo:slo ~hi:(s 16) ~at:o)
         (function
           | Ok (N.Array { values = l; _ }, N.Array { values = r; _ }) ->
               Expr.Infix.(
                 l == Expr.list_sub ~lst:edk ~start:(i 0) ~size:j
                 && r == Expr.list_sub ~lst:edk ~start:j ~size:(i 2 - j))
           | _ -> Expr.false_));
  (* the right half read as single(int64) at [o] where it is one element *)
  let right =
    N.Array
      {
        chunk = int64;
        values = Expr.list_sub ~lst:edk ~start:j ~size:Expr.Infix.(i 2 - j);
        ranged = false;
        defined = false;
      }
  in
  let facts1 = Expr.Infix.(o == s 8) :: facts in
  if Sys.getenv_opt "CSE_TEST_DEBUG" <> None then
    dump "consume_fixed_sym"
      (pp_res Fmt.(Dump.list Expr.pp))
      (run ~types ~facts:facts1
         (N.consume Single right ~lo:o ~hi:Expr.Infix.(o + i 8) ~ins:[ i64 ]));
  check "consume_fixed_sym (:465): the element the start names"
    (all_entail ~types ~facts:facts1
       (N.consume Single right ~lo:o ~hi:Expr.Infix.(o + i 8) ~ins:[ i64 ])
       (function
         | Ok [ Expr.EList [ Lit (String "long"); x ] ] ->
             Expr.Infix.(x == Expr.list_nth_e edk j)
         | Ok [ v ] -> Expr.Infix.(v == Expr.list_nth_e edk j)
         | _ -> Expr.false_))

(* zeros: split_zeros_lit (:507), consume_zeros_lit (:514), split_zeros_sym
   (:525), consume_zeros_sym (:537); load_window_readings (:657) *)
let () =
  let z = N.Zeros in
  check "split_zeros_lit (:507)"
    (values (run (N.split z ~lo:(i 0) ~hi:(i 16) ~at:(i 8))) = [ Ok (z, z) ]);
  check "consume_zeros_lit (:514)"
    (values
       (run
          (Delayed.bind
             (N.merge ~left:z ~lo:(i 0) ~mid:(i 8) ~right:z ~hi:(i 16))
             (fun m -> N.consume Zeros m ~lo:(i 0) ~hi:(i 16) ~ins:[ i 16 ])))
    = [ Ok [] ]);
  let o = lv "#o" and shi = lv "#hi" in
  check "split_zeros_sym (:525)"
    (values (run (N.split z ~lo:slo ~hi:shi ~at:o)) = [ Ok (z, z) ]);
  check "consume_zeros_sym (:537; zeros_readings OX, :584)"
    (values
       (run
          (Delayed.bind (N.merge ~left:z ~lo:slo ~mid:o ~right:z ~hi:shi)
             (fun m -> N.consume Zeros m ~lo:slo ~hi:shi ~ins:[ shi ])))
    = [ Ok [] ]);
  check "load_window_readings (:657): zeros read 0 at the pointer chunk"
    (values (run (N.load z ~lo:slo ~hi:(s 8) ~chunk:int64))
    = [ Ok (tlong (i 0)) ]);
  check "zeros are no array of zeros (consume zeros over an array declines)"
    (List.for_all is_error
       (values
          (run
             (N.consume Zeros
                (N.Array
                   {
                     chunk = int8u;
                     values = Expr.EList [ i 0; i 0 ];
                     ranged = false;
                     defined = false;
                   })
                ~lo:(i 0) ~hi:(i 2)
                ~ins:[ i 2 ]))))

(* load_merge_readings (:678): zeros of symbolic width beside a 4-byte single,
   loaded at the pointer chunk *)
let () =
  let w = lv "#w" in
  let types = [ ("#w", Type.IntType) ] in
  let single5 = N.Single { chunk = int32; value = SV.SVint (i 5) } in
  let m =
    N.merge ~left:N.Zeros ~lo:(i 0) ~mid:w ~right:single5
      ~hi:Expr.Infix.(w + i 4)
  in
  check "zeros beside an int32 single: decay or side by side, one branch each"
    (List.length (run ~types ~facts:Expr.Infix.[ i 0 < w ] m) = 2);
  let read =
    Delayed.bind m (fun n ->
        N.load n ~lo:(i 0) ~hi:Expr.Infix.(w + i 4) ~chunk:int64)
  in
  let expected = tlong (iz (Z.mul (Z.of_int 5) (Z.shift_left Z.one 32))) in
  check "load_merge_readings (:678): under w == 4 the load reads 5 * 2^32"
    (all_entail ~types
       ~facts:Expr.Infix.[ w == i 4 ]
       read
       (function
         | Ok v -> v == expected
         | Error _ -> Expr.false_));
  (* the merge read through its cells, side by side, with w == 4 decided
     only by the reader's boundary branches *)
  let side = N.Merged { left = N.Zeros; lwidth = w; right = single5 } in
  check "a merge of symbolic left width read by boundary branches"
    (all_entail ~types
       ~facts:Expr.Infix.[ w == i 4 ]
       (N.load side ~lo:(i 0) ~hi:(i 8) ~chunk:int64)
       (function
         | Ok v -> v == expected
         | Error _ -> Expr.false_))

(* restore_readings (:694), restore_byte_reading (:738): an element of unknown
   kind consumed as a single *)
let () =
  let e = lv "#e" in
  let el ch =
    N.Array
      { chunk = ch; values = Expr.EList [ e ]; ranged = false; defined = false }
  in
  let r ch w =
    values
      (run
         (N.consume Single (el ch) ~lo:(i 0) ~hi:(i w)
            ~ins:[ Expr.string (A.name_of_chunk ch) ]))
  in
  let r64 = r int64 8 in
  if Sys.getenv_opt "CSE_TEST_DEBUG" <> None then
    dump "restore int64"
      (pp_res Fmt.(Dump.list Expr.pp))
      (run
         (N.consume Single (el int64) ~lo:(i 0) ~hi:(i 8)
            ~ins:[ Expr.string "int64" ]));
  check
    "restore_readings (:694): int64 element as integer, pointer or undefined"
    (List.sort compare r64
    = List.sort compare [ Ok [ tlong e ]; Ok [ e ]; Ok [ undef ] ]);
  let r8 = r int8u 1 in
  check
    "restore_byte_reading (:738): int8u element as integer or undefined, a \
     fragment declines"
    (List.length r8 = 3
    && List.mem (Ok [ tint e ]) r8
    && List.mem (Ok [ undef ]) r8 && List.exists is_error r8)

(* CellsChecks.v *)
let () =
  let e = lv "#e" in
  let types = [ ("#e", Type.IntType) ] in
  let i16 = N.Single { chunk = int16s; value = SV.SVint e } in
  check "bytes_of_int16 (CellsChecks.v:47): two bytes, little-endian"
    (all_entail ~types
       (N.consume Array i16 ~lo:(i 0) ~hi:(i 2)
          ~ins:[ i 2; Expr.string "int8unsigned" ])
       (function
         | Ok [ Expr.EList [ b0; b1 ] ] ->
             Expr.Infix.(
               b0 == Expr.BinOp (e, IMod, i 256)
               && b1 == Expr.BinOp (Expr.BinOp (e, IDiv, i 256), IMod, i 256))
         | _ -> Expr.false_));
  check "bytes_of_int16 at e = -2 is [254; 255]"
    (values
       (run
          (N.consume Array
             (N.Single { chunk = int16s; value = SV.SVint (i (-2)) })
             ~lo:(i 0) ~hi:(i 2)
             ~ins:[ i 2; Expr.string "int8unsigned" ]))
    = [ Ok [ Expr.EList [ i 254; i 255 ] ] ]);
  let zeros8 =
    N.Array
      {
        chunk = int8u;
        values = Expr.EList (List.init 8 (fun _ -> i 0));
        ranged = false;
        defined = false;
      }
  in
  check "long_of_zero_bytes (CellsChecks.v:76)"
    (values (run (N.consume Single zeros8 ~lo:(i 0) ~hi:(i 8) ~ins:[ i64 ]))
    = [ Ok [ tlong (i 0) ] ]);
  let sp = N.Single { chunk = int64; value = SV.Sptr ("$l_b", lv "#po") } in
  (* CellsChecks.v:106 reads the eight fragment values, as an array of the
     class {{ "ptr" }} does here; one with no class holds integers in [0, 255],
     so it is not read over a pointer *)
  check "frags_of_ptr (CellsChecks.v:106): the eight fragments"
    (values
       (run
          (N.consume Array sp ~lo:(i 0) ~hi:(i 8)
             ~ins:[ i 8; Expr.string "int8unsigned"; N.fragment_class_expr ]))
    = [
        Ok
          [
            Expr.EList
              (List.init 8 (fun k ->
                   Expr.EList
                     [
                       Expr.loc_from_loc_name "$l_b";
                       Expr.Infix.((lv "#po" * i 8) + i k);
                     ]));
          ];
      ]);
  check "frags_of_ptr (CellsChecks.v:106): no byte array over a pointer"
    (match
       values
         (run
            (N.consume Array sp ~lo:(i 0) ~hi:(i 8)
               ~ins:[ i 8; Expr.string "int8unsigned" ]))
     with
    | [ r ] -> is_error r
    | _ -> false);
  let b0 = lv "#b0" and b1 = lv "#b1" in
  let btypes = [ ("#b0", Type.IntType); ("#b1", Type.IntType) ] in
  let two =
    N.Array
      {
        chunk = int8u;
        values = Expr.EList [ b0; b1 ];
        ranged = false;
        defined = false;
      }
  in
  check "int16_of_bytes (CellsChecks.v:138): the reassembly, wrapped"
    (all_entail ~types:btypes
       (N.consume Single two ~lo:(i 0) ~hi:(i 2)
          ~ins:[ Expr.string "int16signed" ])
       (function
         | Ok [ v ] ->
             let u =
               Expr.Infix.(
                 Expr.BinOp (b0, IMod, i 256)
                 + (Expr.BinOp (b1, IMod, i 256) * i 256))
             in
             v
             == tint
                  Expr.Infix.(Expr.BinOp (u + i 32768, IMod, i 65536) - i 32768)
         | _ -> Expr.false_))

(* ------------------------------------------------------------------ *)
(* Loads, stores, splits and merges beyond the Rocq checks              *)
(* ------------------------------------------------------------------ *)

let () =
  let x = lv "#x" in
  let types = [ ("#x", Type.IntType) ] in
  let sx = N.Single { chunk = int8s; value = SV.SVint x } in
  let load facts =
    run ~types ~facts (N.load sx ~lo:(i 0) ~hi:(i 1) ~chunk:int8s)
  in
  check "a symbolic int8 load forks on its range (IntSingle.v:1756)"
    (List.length (load []) = 2);
  check "in range, the load is the stored value"
    (values (load Expr.Infix.[ i 0 <= x; x < i 100 ]) = [ Ok (tint x) ]);
  check "out of range, the load is the wrap"
    (values (load Expr.Infix.[ x == i 300 ]) = [ Ok (tint (A.wrap int8s x)) ]);
  check "int16s stored, read at int16u: the wrap at int16u"
    (values
       (run
          (N.load
             (N.Single { chunk = int16s; value = SV.SVint (i (-1)) })
             ~lo:(i 0) ~hi:(i 2) ~chunk:int16u))
    = [ Ok (tint (i 65535)) ]);
  (* a cut through an int32 keeps the integer, a slice of it on each side *)
  let e = lv "#e" in
  let s32 = N.Single { chunk = int32; value = SV.SVint e } in
  (match values (run (N.split s32 ~lo:(i 0) ~hi:(i 4) ~at:(i 1))) with
  | [ Ok (first, rest) ] ->
      check "split of an int32 at 1: two slices of it"
        (first = N.slice s32 ~from:0 ~len:1 && rest = N.slice s32 ~from:1 ~len:3);
      check "the first byte reads back with no fork"
        (values (run (N.load first ~lo:(i 0) ~hi:(i 1) ~chunk:int8u))
        = [ Ok (tint (A.byte_of e 0)) ])
  | _ -> check "split of an int32 at 1" false);
  check "split of an int32 at a symbolic point: one branch per byte boundary"
    (List.length
       (run
          ~facts:Expr.Infix.[ i 0 < lv "#d"; lv "#d" < i 4 ]
          (N.split s32 ~lo:(i 0) ~hi:(i 4) ~at:(lv "#d")))
    = 3);
  (* undefined beside defined content: undefined merges as zeros do *)
  let beside =
    values
      (run (N.merge ~left:N.Undef ~lo:(i 0) ~mid:(i 4) ~right:s32 ~hi:(i 8)))
  in
  check "undefined beside a value at its chunk merges to one run"
    (match beside with
    | [ N.Array { chunk; _ } ] -> Chunk.equal chunk int32
    | _ -> false);
  check "a single over undefined memory reads undefined"
    (values
       (run
          (N.consume Single N.Undef ~lo:(i 0) ~hi:(i 4)
             ~ins:[ Expr.string "int32" ]))
    = [ Ok [ undef ] ]);
  check "an array over undefined memory reads undefined elements"
    (values
       (run
          (N.consume Array N.Undef ~lo:(i 0) ~hi:(i 4)
             ~ins:[ i 4; Expr.string "int8unsigned" ]))
    = [ Ok [ Expr.EList [ undef; undef; undef; undef ] ] ]);
  check "folds: zeros and undefined only"
    (N.folds N.Zeros && N.folds N.Undef && not (N.folds s32));
  (* an array beside zeros of symbolic width (vector.c's realloc) *)
  let w = lv "#w" in
  let arr =
    N.Array
      { chunk = int32; values = lv "#xs"; ranged = false; defined = false }
  in
  let joined =
    run
      ~types:[ ("#w", Type.IntType); ("#xs", Type.ListType) ]
      ~facts:Expr.Infix.[ Expr.BinOp (w, IMod, i 4) == i 0; i 0 < w ]
      (N.merge ~left:arr ~lo:(i 0) ~mid:(i 8) ~right:N.Zeros
         ~hi:Expr.Infix.(i 8 + w))
  in
  check "int array beside dividing zeros: one run, x ++ l-repeat(0, w / 4)"
    (values joined
    = [
        N.Array
          {
            chunk = int32;
            values =
              Expr.list_cat (lv "#xs")
                (Expr.list_repeat (i 0) (Expr.BinOp (w, IDiv, i 4)));
            ranged = false;
            defined = false;
          };
      ])

(* a cut inside one element of unknown kind: the element is kept as two slices
   and no kind is read (Compact_Node.sarr_split) *)
let () =
  let a =
    N.Array { chunk = int64; values = edk; ranged = false; defined = false }
  in
  let e0 = Expr.list_nth edk 0 in
  let sl from len =
    N.slice
      (N.arr_node ~ranged:false int64 (Expr.EList [ e0 ]) (i 1))
      ~from ~len
  in
  let bs = run ~types:ints (N.split a ~lo:(i 0) ~hi:(i 16) ~at:(i 3)) in
  check
    "a cut inside element 0 of a 2-element int64 array: one branch, no kind \
     read"
    (List.length bs = 1);
  match values bs with
  | [ Ok (left, right) ] ->
      check
        "the left side is a slice of element 0; the right one beside element 1 \
         at int64"
        (left = sl 0 3
        && right
           = N.Merged
               {
                 left = sl 3 5;
                 lwidth = i 5;
                 right =
                   N.Array
                     {
                       chunk = int64;
                       values = Expr.EList [ Expr.list_nth edk 1 ];
                       ranged = false;
                       defined = false;
                     };
               });
      check "a slice cut again: two slices of the element, one branch"
        (values (run (N.split (sl 3 5) ~lo:(i 3) ~hi:(i 8) ~at:(i 5)))
        = [ Ok (sl 3 2, sl 5 3) ]);
      check "the right side's export: a part of the element, then an array"
        (match N.assertions right ~lo:(i 3) ~hi:(i 16) with
        | [ (s1, Part, ins, [ e ]); (s2, Array, _, _) ] ->
            s1 = i 3
            && s2 = i 8
            && ins
               = [ A.chunk_expr int64; i 3; i 8; EList [ Expr.string "elem" ] ]
            && e = e0
        | _ -> false)
  | _ -> check "a cut inside element 0 of a 2-element int64 array" false

(* a cut inside one element of known kind: a slice of the element on each side,
   and the merged leaf exports both of its resources *)
let () =
  let e1 = Expr.list_nth edk 1 in
  let int64s values =
    N.Array
      {
        chunk = int64;
        values = Expr.EList values;
        ranged = false;
        defined = false;
      }
  in
  let cut first =
    values
      (run ~types:ints
         (N.split (int64s [ first; e1 ]) ~lo:(i 0) ~hi:(i 16) ~at:(i 3)))
  in
  let sides (whole : N.t) =
    ( N.slice whole ~from:0 ~len:3,
      N.Merged
        {
          left = N.slice whole ~from:3 ~len:5;
          lwidth = i 5;
          right = int64s [ e1 ];
        } )
  in
  let exported right =
    match N.assertions right ~lo:(i 3) ~hi:(i 16) with
    | [
     (s1, Sigs.Part, [ ch1; from; upto ], [ v ]);
     (s2, Sigs.Array, [ count; ch2 ], _);
    ] -> Some ((s1, ch1, from, upto, v), (s2, count, ch2))
    | _ -> None
  in
  let part v = (i 3, A.chunk_expr int64, i 3, i 8, v) in
  let rest = (i 8, i 1, A.chunk_expr int64) in
  match (cut (ptr 3), cut (i 0x0102)) with
  | [ Ok pointer ], [ Ok number ] ->
      check
        "a cut inside a pointer element of an int64 array: one branch, a slice \
         of the pointer on each side, element 1 at int64"
        (pointer
        = sides (Single { chunk = int64; value = SV.Sptr ("$l_b", i 3) }));
      check "... inside an integer element: slices of the integer"
        (number = sides (Single { chunk = int64; value = SVlong (i 0x0102) }));
      check "the merged leaf's assertions: a part of the pointer, then an array"
        (exported (snd pointer) = Some (part (ptr 3), rest));
      check "the merged leaf's assertions: a part of the integer, then an array"
        (exported (snd number) = Some (part (tlong (i 0x0102)), rest))
  | _ -> check "a cut inside a known element of an int64 array" false

(* assertions round-trip: producing a leaf's resources gives the leaf back *)
let () =
  let roundtrip name ?(types = []) leaf lo hi =
    let res = N.assertions leaf ~lo ~hi in
    let produced =
      Delayed.all
        (List.map
           (fun (start, p, ins, outs) ->
             Delayed.map (N.produce p ~lo:start ~ins ~outs) (fun (n, h) ->
                 (start, n, h)))
           res)
    in
    let rec rebuild = function
      | [] -> Delayed.return None
      | [ (_, n, h) ] -> Delayed.return (Some (n, h))
      | (s, n, h) :: rest ->
          Delayed.bind (rebuild rest) (function
            | None -> Delayed.return None
            | Some (n', h') ->
                Delayed.map (N.merge ~left:n ~lo:s ~mid:h ~right:n' ~hi:h')
                  (fun m -> Some (m, h')))
    in
    let bs = run ~types (Delayed.bind produced rebuild) in
    check
      ("assertions round-trip: " ^ name)
      (bs <> []
      && List.for_all
           (fun b ->
             match Branch.value b with
             | Some (n, h) ->
                 (n = leaf
                 ||
                 match leaf with
                 | N.Merged _ -> true
                 | _ -> false)
                 && h = hi
             | None -> false)
           bs)
  in
  roundtrip "zeros" N.Zeros (i 0) (lv "#hi");
  roundtrip "undef" N.Undef (lv "#lo") (lv "#hi");
  roundtrip "an int single"
    (N.Single { chunk = int32; value = SV.SVint (lv "#x") })
    (i 0) (i 4)
    ~types:[ ("#x", Type.IntType) ];
  roundtrip "a pointer single" ptr_node (i 0) (i 8);
  roundtrip "an array of symbolic count"
    (N.Array { chunk = int64; values = edk; ranged = false; defined = false })
    slo
    Expr.Infix.(slo + (i 8 * lv "#k"))
    ~types:ints;
  roundtrip "a byte array"
    (N.Array
       {
         chunk = int8u;
         values = Expr.EList [ i 1; i 2; i 3 ];
         ranged = true;
         defined = false;
       })
    (i 0) (i 3);
  roundtrip "a run of a pointer's fragments"
    (N.Array
       {
         chunk = int8u;
         values =
           Expr.EList
             (List.init 3 (fun k ->
                  Expr.EList [ loc; Expr.Infix.((lv "#po" * i 8) + i k) ]));
         ranged = false;
         defined = false;
       })
    (i 3) (i 6);
  roundtrip "a slice of a pointer" (N.slice ptr_node ~from:3 ~len:5) (i 3) (i 8);
  roundtrip "a slice of an integer"
    (N.slice
       (N.Single { chunk = int32; value = SV.SVint (lv "#x") })
       ~from:1 ~len:2)
    (i 5) (i 7)
    ~types:[ ("#x", Type.IntType) ];
  let element ?(ranged = false) ?(defined = false) chunk =
    N.slice
      (N.arr_node ~ranged ~defined chunk
         (Expr.EList [ Expr.list_nth edk 0 ])
         (i 1))
      ~from:1 ~len:2
  in
  roundtrip "a slice of an element of unknown kind" (element int64) (i 1) (i 3)
    ~types:ints;
  roundtrip "a slice of an element at int32"
    (element ~ranged:true int32)
    (i 1) (i 3) ~types:ints;
  roundtrip "a slice of a float"
    (N.slice
       (N.Single { chunk = Chunk.Mfloat64; value = SV.SVfloat (lv "#fl") })
       ~from:1 ~len:2)
    (i 1) (i 3)
    ~types:[ ("#fl", NumberType) ];
  check "a slice of an element of a defined array: a part of the integer"
    (match
       N.assertions
         (element ~ranged:true ~defined:true int32)
         ~lo:(i 1) ~hi:(i 3)
     with
    | [ (_, Part, [ _; from; upto ], [ EList [ Lit (String "int"); e ] ]) ] ->
        Expr.equal from (i 1)
        && Expr.equal upto (i 3)
        && Expr.equal e (Expr.list_nth edk 0)
    | _ -> false);
  check "... with its type and its range"
    (N.assertions_others
       (element ~ranged:true ~defined:true int32)
       ~lo:(i 1) ~hi:(i 3)
    = List.map
        (fun e -> Asrt.Pure e)
        (N.ranged_facts int32 (Expr.list_nth edk 0)));
  check "a slice of an element that may be out of its chunk's range: refused"
    (match N.assertions (element int32) ~lo:(i 1) ~hi:(i 3) with
    | _ -> false
    | exception Failure _ -> true)

(* floats: the port's own single, the value at its chunk and undefined at
   any other, as Gillian-C's *)
let () =
  let f32 = Chunk.Mfloat32 in
  let fl = Expr.EList [ Expr.string "single"; Expr.Lit (Num 1.5) ] in
  let sf = N.Single { chunk = f32; value = SV.SVsingle (Expr.Lit (Num 1.5)) } in
  check "a float stored at its chunk" (store f32 fl = Some sf);
  check "a float stored at int32 is undefined" (store int32 fl = Some N.Undef);
  check "an integer stored at float32 is undefined"
    (store f32 (tint (i 1)) = Some N.Undef);
  check "a float loads at its chunk"
    (values (run (N.load sf ~lo:(i 0) ~hi:(i 4) ~chunk:f32)) = [ Ok fl ]);
  check "a float loads undefined at int32"
    (values (run (N.load sf ~lo:(i 0) ~hi:(i 4) ~chunk:int32)) = [ Ok undef ]);
  let low = N.slice sf ~from:0 ~len:2 and high = N.slice sf ~from:2 ~len:2 in
  check "a cut float leaves a slice of it on each side"
    (values (run (N.split sf ~lo:(i 0) ~hi:(i 4) ~at:(i 2)))
    = [ Ok (low, high) ]);
  let both = N.Merged { left = low; lwidth = i 2; right = high } in
  check "... which put together again are the float"
    (values (run (N.load both ~lo:(i 0) ~hi:(i 4) ~chunk:f32)) = [ Ok fl ]);
  check "... and are no undefined memory"
    (List.for_all
       (fun n ->
         match
           values (run (N.consume Hole n ~lo:(i 0) ~hi:(i 2) ~ins:[ i 2 ]))
         with
         | [ Error _ ] -> true
         | _ -> false)
       [ low; both ])

(* a float load over other content: the window read as an integer of its
   width, 0.0 where that integer is 0 and undefined elsewhere; at float32 and
   float64, over each way zero bytes arise and over each content that is not
   zero bytes *)
let () =
  let f32 = Chunk.Mfloat32 and f64 = Chunk.Mfloat64 in
  let num x = Expr.Lit (Num x) in
  let at ch name = Fmt.str "%s: %s" (Chunk.to_string ch) name in
  let fval ch x =
    Expr.EList
      [ Expr.string (if Chunk.equal ch f32 then "single" else "float"); num x ]
  in
  let fsingle ch x =
    N.Single
      {
        chunk = ch;
        value =
          (if Chunk.equal ch f32 then SV.SVsingle (num x)
           else SV.SVfloat (num x));
      }
  in
  let load ?types ?facts t ch =
    values
      (run ?types ?facts (N.load t ~lo:(i 0) ~hi:(i (A.size ch)) ~chunk:ch))
  in
  let bytes ?(ranged = false) xs =
    N.Array { chunk = int8u; values = Expr.EList xs; ranged; defined = false }
  in
  let reads name ?types ?facts t ch expected =
    check (at ch name) (load ?types ?facts t ch = [ Ok expected ])
  in
  let zero ch = fval ch 0. in
  List.iter
    (fun ch ->
      let w = A.size ch in
      let zs = List.init w (fun _ -> i 0) in
      let p = Expr.EList [ loc; lv "#po" ] in
      let frags k n = List.init n (fun j -> P.frag_value (p, i (k + j))) in
      (* the float at its chunk *)
      reads "a float stored at its chunk" (fsingle ch 2.5) ch (fval ch 2.5);
      (* zero bytes, however they arise *)
      reads "a zeros node reads 0.0" N.Zeros ch (zero ch);
      reads "zero bytes stored one at a time read 0.0" (bytes zs) ch (zero ch);
      reads "an integer 0 of the chunk's width reads 0.0"
        (if w = 4 then N.Single { chunk = int32; value = SV.SVint (i 0) }
         else N.Single { chunk = int64; value = SV.SVlong (i 0) })
        ch (zero ch);
      reads "zeros beside zero bytes read 0.0"
        (N.Merged
           {
             left = N.Zeros;
             lwidth = i (w / 2);
             right = bytes (List.init (w / 2) (fun _ -> i 0));
           })
        ch (zero ch);
      reads "an integer 0 beside zeros reads 0.0"
        (N.Merged
           {
             left = N.Single { chunk = int16s; value = SV.SVint (i 0) };
             lwidth = i 2;
             right = N.Zeros;
           })
        ch (zero ch);
      (* anything else reads undefined, with no branch *)
      reads "one non-zero byte among zeros reads undefined"
        (bytes (List.mapi (fun k z -> if k = 2 then i 1 else z) zs))
        ch undef;
      reads "an undefined byte among zeros reads undefined"
        (N.Merged { left = N.Zeros; lwidth = i (w - 1); right = N.Undef })
        ch undef;
      reads "pieces of a pointer read undefined" (bytes (frags 0 w)) ch undef;
      (* at float32, half of a float64; at float64, two floats at float32 *)
      reads "a float at the other chunk reads undefined"
        (if w = 4 then
           match
             values
               (run (N.split (fsingle f64 0.) ~lo:(i 0) ~hi:(i 8) ~at:(i 4)))
           with
           | [ Ok (half, _) ] -> half
           | _ -> N.Zeros
         else
           N.Merged
             { left = fsingle f32 0.; lwidth = i 4; right = fsingle f32 0. })
        ch undef)
    [ f32; f64 ];
  reads "a whole pointer reads undefined"
    (N.Single { chunk = int64; value = SV.Sptr ("$l_b", i 3) })
    f64 undef;
  (* bytes of unknown value: 0.0 where they are all zero, undefined where they
     are not, each under its condition *)
  let outcomes ?types ?facts t ch zero_cond =
    run ?types ?facts
      (Delayed.bind
         (N.load t ~lo:(i 0) ~hi:(i (A.size ch)) ~chunk:ch)
         (fun r ->
           let goal =
             if r = Ok (zero ch) then zero_cond else Expr.Infix.not zero_cond
           in
           Delayed.map (Delayed.entails [] goal) (fun b -> (r, b))))
    |> values
  in
  let two_ways name ?types ?facts t ch zero_cond =
    let os = outcomes ?types ?facts t ch zero_cond in
    check (at ch name)
      (List.length os = 2
      && List.mem (Ok (zero ch), true) os
      && List.mem (Ok undef, true) os)
  in
  let bvars n = List.init n (fun k -> lv (Fmt.str "#b%d" k)) in
  let btypes n = List.init n (fun k -> (Fmt.str "#b%d" k, Type.IntType)) in
  let all_zero es = Expr.conjunct (List.map (fun e -> e == i 0) es) in
  List.iter
    (fun ch ->
      let w = A.size ch in
      two_ways
        "bytes of unknown value: 0.0 where all are zero, undefined where not"
        ~types:(btypes w)
        (bytes ~ranged:true (bvars w))
        ch
        (all_zero (bvars w));
      reads "bytes of unknown value the path makes zero: 0.0, one branch"
        ~types:(btypes w)
        ~facts:(List.map (fun b -> b == i 0) (bvars w))
        (bytes ~ranged:true (bvars w))
        ch (zero ch);
      reads
        "bytes of unknown value the path makes non-zero: undefined, one branch"
        ~types:(btypes w)
        ~facts:[ lv "#b1" == i 3 ]
        (bytes ~ranged:true (bvars w))
        ch undef)
    [ f32; f64 ];
  let x = lv "#x" and y = lv "#y" in
  let int_range e = Expr.Infix.[ i (-2147483648) <= e; e < i 2147483648 ] in
  let long_range e =
    let h = Z.shift_left Z.one 63 in
    Expr.Infix.[ iz (Z.neg h) <= e; e < iz h ]
  in
  let sx = N.Single { chunk = int32; value = SV.SVint x } in
  let sy = N.Single { chunk = int64; value = SV.SVlong y } in
  two_ways "an int of unknown value: 0.0 where it is 0, undefined where not"
    ~types:[ ("#x", Type.IntType) ]
    ~facts:(int_range x) sx f32
    (x == i 0);
  two_ways "a long of unknown value: 0.0 where it is 0, undefined where not"
    ~types:[ ("#y", Type.IntType) ]
    ~facts:(long_range y) sy f64
    (y == i 0);
  reads "an int the path makes 0: 0.0, one branch"
    ~types:[ ("#x", Type.IntType) ]
    ~facts:[ x == i 0 ]
    sx f32 (zero f32);
  reads "an int the path makes positive: undefined, one branch"
    ~types:[ ("#x", Type.IntType) ]
    ~facts:Expr.Infix.[ i 0 < x; x < i 100 ]
    sx f32 undef

(* the kind assignment: a wide read over byte elements of unknown kind
   branches per element (Ptr_Single.scells_decode) *)
let () =
  let b0 = lv "#c0" and b1 = lv "#c1" in
  let two =
    N.Array
      {
        chunk = int8u;
        values = Expr.EList [ b0; b1 ];
        ranged = false;
        defined = false;
      }
  in
  let bs = run (N.load two ~lo:(i 0) ~hi:(i 2) ~chunk:int16s) in
  check "two bytes of unknown kind read at int16: nine kind assignments"
    (List.length bs = 9);
  check "only the all-integer assignment reads an integer"
    (List.length (List.filter (fun v -> v <> Ok undef) (values bs)) = 1)

(* cutting a leaf that is two pieces: at their boundary, and inside one *)
let () =
  let a =
    N.Array
      {
        chunk = int64;
        values = Expr.EList [ i 0x0102; i 7 ];
        ranged = false;
        defined = false;
      }
  in
  match values (run (N.split a ~lo:(i 0) ~hi:(i 16) ~at:(i 3))) with
  | [ Ok (left, right) ] ->
      let first : N.t = Single { chunk = int64; value = SVlong (i 0x0102) } in
      let second : N.t = Single { chunk = int64; value = SVlong (i 7) } in
      let bytes from upto = N.slice first ~from ~len:(upto - from) in
      check "a cut at 3 of an int64 array: three bytes of a value on the left"
        (left = bytes 0 3);
      check "the right side: its five others, then the second value at int64"
        (right = N.Merged { left = bytes 3 8; lwidth = i 5; right = second });
      check "cut at the pieces' boundary"
        (values (run (N.split right ~lo:(i 3) ~hi:(i 16) ~at:(i 8)))
        = [ Ok (bytes 3 8, second) ]);
      check "cut inside the left piece"
        (values (run (N.split right ~lo:(i 3) ~hi:(i 16) ~at:(i 5)))
        = [
            Ok
              ( bytes 3 5,
                N.Merged { left = bytes 5 8; lwidth = i 3; right = second } );
          ]);
      let rejoined =
        Delayed.bind
          (N.merge ~left ~lo:(i 0) ~mid:(i 3) ~right ~hi:(i 16))
          (fun m -> N.consume Array m ~lo:(i 0) ~hi:(i 16) ~ins:[ i 2; i64 ])
      in
      check "the two sides rejoined read back as the array at int64"
        (values (run rejoined) = [ Ok [ Expr.EList [ i 0x0102; i 7 ] ] ])
  | _ -> check "a cut at 3 of an int64 array" false

(* An array built by stores has elements whose kind the stores' branches
   decided, so a read never takes the pointer branch of the kind test *)
let () =
  let x = lv "#sx" and y = lv "#sy" in
  let open Delayed.Syntax in
  let d =
    let* a = N.store ~chunk:int64 (tlong x) in
    let* b = N.store ~chunk:int64 (tlong y) in
    match (a, b) with
    | Ok a, Ok b -> (
        let* m = N.merge ~left:a ~lo:(i 0) ~mid:(i 8) ~right:b ~hi:(i 16) in
        let* sp = N.split m ~lo:(i 0) ~hi:(i 16) ~at:(i 8) in
        match sp with
        | Ok (l, r) ->
            let* v1 = N.load l ~lo:(i 0) ~hi:(i 8) ~chunk:int64 in
            let+ v2 = N.load r ~lo:(i 8) ~hi:(i 16) ~chunk:int64 in
            Some (m, [ v1; v2 ])
        | Error _ -> Delayed.return None)
    | _ -> Delayed.return None
  in
  let bs = values (run d) in
  let is_long = function
    | Ok (Expr.EList [ Lit (String "long"); _ ]) -> true
    | _ -> false
  in
  let stored_both =
    List.filter_map
      (function
        | Some (N.Array { chunk; values = Expr.EList [ a; b ]; _ }, vs)
          when Chunk.equal chunk int64 && a = x && b = y -> Some vs
        | _ -> None)
      bs
  in
  check "stores merged at int64 make one array of the two stored values"
    (stored_both <> []);
  check
    "a read of a stored element is an integer on every branch, never a pointer"
    (List.for_all (List.for_all is_long) stored_both);
  check "no branch reads a stored value as a bare pointer"
    (List.for_all
       (function
         | Some (_, vs) -> List.for_all (fun v -> v <> Ok x && v <> Ok y) vs
         | None -> true)
       bs)

(* assertions_others, lvars, alocs *)
let () =
  let x = lv "#ox" in
  let sx = N.Single { chunk = int32; value = SV.SVint x } in
  check "assertions_others of an int single: its value's type"
    (N.assertions_others sx ~lo:(i 0) ~hi:(i 4)
    = [ Asrt.Types [ (x, Type.IntType) ] ]);
  check "assertions_others of an array of symbolic list: its length"
    (N.assertions_others
       (N.Array { chunk = int64; values = edk; ranged = false; defined = false })
       ~lo:(i 0) ~hi:(i 16)
    = [ Asrt.Pure (Expr.list_length edk == i 2) ]);
  check "assertions_others of a literal list: nothing"
    (N.assertions_others
       (N.Array
          {
            chunk = int8u;
            values = Expr.EList [ i 1; i 2 ];
            ranged = false;
            defined = false;
          })
       ~lo:(i 0) ~hi:(i 2)
    = []);
  let al = N.Single { chunk = int64; value = SV.Sptr ("#loc_a", lv "#oo") } in
  let m = N.Merged { left = sx; lwidth = lv "#ow"; right = al } in
  let ss l = Gillian.Utils.Containers.SS.of_list l in
  check "lvars of a merge: both pieces and the width"
    (Gillian.Utils.Containers.SS.equal (N.lvars m) (ss [ "#ox"; "#ow"; "#oo" ]));
  check "alocs of a pointer single"
    (Gillian.Utils.Containers.SS.equal (N.alocs m) (ss [ "#loc_a" ]))

(* substitution: a substituted node reads as the node of the substituted values *)
let () =
  let subst pairs e =
    List.fold_left
      (fun e (v, w) ->
        Expr.subst_expr_for_expr ~to_subst:(lv v) ~subst_with:w e)
      e pairs
  in
  let le_subst =
    subst [ ("#tx", i 300); ("#tw", i 2); ("#tl", Expr.ALoc "#loc_b") ]
  in
  let sx = N.Single { chunk = int16s; value = SV.SVint (lv "#tx") } in
  let read n lo hi ch = values (run (N.load n ~lo ~hi ~chunk:ch)) in
  let sub = N.substitution ~le_subst sx in
  check "a substituted single reads as the single of the substituted value"
    (read sub (i 0) (i 2) int16s
    = read (Option.get (store int16s (tint (i 300)))) (i 0) (i 2) int16s);
  let m =
    N.Merged
      {
        left =
          N.Array
            {
              chunk = int8u;
              values = Expr.EList [ lv "#tx"; i 1 ];
              ranged = false;
              defined = false;
            };
        lwidth = lv "#tw";
        right = N.Zeros;
      }
  in
  check "a substituted merge reads as the merge of the substituted pieces"
    (read (N.substitution ~le_subst m) (i 0) (i 4) int32
    = read
        (N.Merged
           {
             left =
               N.Array
                 {
                   chunk = int8u;
                   values = Expr.EList [ i 300; i 1 ];
                   ranged = false;
                   defined = false;
                 };
             lwidth = i 2;
             right = N.Zeros;
           })
        (i 0) (i 4) int32);
  let p = N.Single { chunk = int64; value = SV.Sptr ("#loc_x", lv "#tx") } in
  check "a substituted pointer names the substituted location and offset"
    (N.substitution
       ~le_subst:(fun e ->
         match e with
         | Expr.ALoc "#loc_x" -> Expr.ALoc "#loc_b"
         | e -> le_subst e)
       p
    = N.Single { chunk = int64; value = SV.Sptr ("#loc_b", i 300) })

(* the node's JSON round-trips *)
let () =
  let nodes =
    [
      N.Zeros;
      N.Undef;
      ptr_node;
      int_node;
      N.Array
        {
          chunk = int8u;
          values = Expr.EList [ i 1; lv "#j" ];
          ranged = false;
          defined = false;
        };
      N.Array { chunk = int8u; values = lv "#d"; ranged = true; defined = true };
      N.Merged { left = N.Zeros; lwidth = lv "#jw"; right = ptr_node };
      N.Single
        { chunk = Chunk.Mfloat64; value = SV.SVfloat (Expr.Lit (Num 2.5)) };
    ]
  in
  check "yojson round trip"
    (List.for_all (fun n -> N.of_yojson (N.to_yojson n) = Ok n) nodes)

(* The long read over a byte array a spec gives with eight elements: an element
   of a produced byte array is undefined or an integer in [0, 255], so the read
   tests each element for undefined, unless the array is in the class
   {{ "int" }}. Measured with no facts on the elements, with a type fact on
   each, with elements that are eight typed variables, and with the class. *)
let () =
  let bytes = lv "#bytes" in
  let measure name ?(types = []) ?(facts = []) ?(cls = []) values_e =
    let leaf =
      run ~types ~facts
        (N.produce Array ~lo:(i 0)
           ~ins:([ i 8; Expr.string "int8unsigned" ] @ cls)
           ~outs:[ values_e ])
    in
    match leaf with
    | [ b ] ->
        let n, _ = Branch.value b in
        let t0 = Unix.gettimeofday () in
        let bs =
          Delayed.resolve ~curr_pc:(Branch.pc b)
            (N.load n ~lo:(i 0) ~hi:(i 8) ~chunk:int64)
        in
        let dt = Unix.gettimeofday () -. t0 in
        let ints =
          List.length
            (List.filter
               (fun v ->
                 match v with
                 | Ok (Expr.EList [ Lit (String "long"); _ ]) -> true
                 | _ -> false)
               (values bs))
        in
        Fmt.pr
          "measure: long read over 8 bytes, %s: %d branches (%d read an \
           integer), %.2fs@."
          name (List.length bs) ints dt;
        Some (List.length bs)
    | _ -> None
  in
  let el k = Expr.list_nth bytes k in
  let none =
    measure "untyped list, no facts" ~types:[ ("#bytes", Type.ListType) ] bytes
  in
  let typed =
    measure "untyped list, a type fact per element"
      ~types:[ ("#bytes", Type.ListType) ]
      ~facts:(List.init 8 (fun k -> N.is_int (el k)))
      bytes
  in
  let vars = List.init 8 (fun k -> lv (Fmt.str "#v%d" k)) in
  let tvars =
    measure "a literal list of eight typed variables"
      ~types:(List.init 8 (fun k -> (Fmt.str "#v%d" k, Type.IntType)))
      (Expr.EList vars)
  in
  let defined =
    measure "untyped list in the class {{ \"int\" }}"
      ~types:[ ("#bytes", Type.ListType) ]
      ~cls:[ N.defined_class_expr ] bytes
  in
  check "eight produced bytes read as a long: a branch per undefined assignment"
    (none = Some 256);
  check "eight produced bytes in the class read as a long: one branch"
    (defined = Some 1);
  check "with a type fact per element: one branch" (typed = Some 1);
  check "with typed variables: one branch" (tvars = Some 1)

let () =
  Fmt.pr "%d passed, %d failed@." !passes !failures;
  if !failures > 0 then exit 1
