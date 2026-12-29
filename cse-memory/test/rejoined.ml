(* The node a reader is given where the slices of one element stand side by side
   ([Node.rejoin]): which pieces it joins, which it leaves, that it has the
   cells of the node it is made from, and what a consume and a load answer over
   it. *)

open Gil_syntax
open Monadic
module N = Cse_memory.Cse_states.PointerNode
module Chunk = Cse_memory.Chunk
module A = Cse_memory.Cse_states.ByteArith

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then incr failures;
  Fmt.pr "%s %s@." (if b then "PASS" else "FAIL") name

let i = Expr.int
let lv x = Expr.LVar x
let int8u = Chunk.Mint8unsigned
let int32 = Chunk.Mint32
let int64 = Chunk.Mint64
let f = lv "#f"
let nth k = Expr.list_nth f k

let types =
  [
    ("#f", Type.ListType);
    ("#a", IntType);
    ("#n", IntType);
    ("#g", ListType);
    ("#u", IntType);
    ("#z", IntType);
  ]

let run d =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, t) -> Engine.Type_env.update gamma x t) types;
  let curr_pc = Pc.make ~pfs:(Engine.PFS.init ()) ~gamma ~matching:false () in
  List.map Branch.value (Delayed.resolve ~curr_pc d)

let only = function
  | [ Ok v ] -> v
  | bs -> Fmt.failwith "%d branches, or a decline" (List.length bs)

let sl ?(ranged = true) ?(defined = false) ?(chunk = int32) elem from len : N.t
    =
  N.slice
    (N.arr_node ~ranged ~defined chunk (EList [ elem ]) Expr.one_i)
    ~from ~len

let many ?(ranged = true) ?(defined = false) ?(chunk = int32) values : N.t =
  Array { chunk; values; ranged; defined }

let one ?ranged ?defined ?chunk e = many ?ranged ?defined ?chunk (EList [ e ])

(* pieces side by side, each but the last with its width *)
let rec beside : (N.t * Expr.t) list -> N.t -> N.t = function
  | [] -> Fun.id
  | (left, lwidth) :: rest ->
      fun last -> Merged { left; lwidth; right = beside rest last }

let kept n = N.rejoin n == n

(* which pieces are joined *)
let () =
  let e = nth 0 and e' = nth 1 in
  check "two slices that cover their element: the element"
    (N.rejoin (beside [ (sl e 0 3, i 3) ] (sl e 3 1)) = one e);
  check "three slices, the first two merged before the third"
    (N.rejoin
       (Merged
          {
            left = beside [ (sl e 0 1, i 1) ] (sl e 1 1);
            lwidth = i 2;
            right = sl e 2 2;
          })
    = one e);
  check "two that touch and do not cover: one slice"
    (N.rejoin (beside [ (sl e 0 1, i 1) ] (sl e 1 2)) = sl e 0 3);
  check "beside a run, at a symbolic width: the element, and the run"
    (let rest = many (Expr.list_sub ~lst:f ~start:(i 1) ~size:(lv "#n")) in
     let before = many (lv "#g") in
     N.rejoin
       (beside [ (before, lv "#n"); (sl e 0 3, i 3); (sl e 3 1, i 1) ] rest)
     = beside [ (before, lv "#n"); (one e, i 4) ] rest);
  check "two elements, each cut"
    (N.rejoin
       (beside
          [ (sl e 0 3, i 3); (sl e 3 1, i 1); (sl e' 0 2, i 2) ]
          (sl e' 2 2))
    = beside [ (one e, i 4) ] (one e'));
  check "what the run recorded is kept"
    (N.rejoin
       (beside [ (sl ~defined:true e 0 3, i 3) ] (sl ~defined:true e 3 1))
     = one ~defined:true e
    && N.rejoin
         (beside [ (sl ~ranged:false e 0 3, i 3) ] (sl ~ranged:false e 3 1))
       = one ~ranged:false e);
  check "left as they are: one slice alone, a gap, the wrong order"
    (List.for_all kept
       [
         sl e 0 3;
         beside [ (sl e 0 1, i 1) ] (sl e 2 2);
         beside [ (sl e 3 1, i 1) ] (sl e 0 3);
       ]);
  check "... slices of two elements, or of one at two chunks"
    (List.for_all kept
       [
         beside [ (sl e 0 3, i 3) ] (sl e' 3 1);
         beside [ (sl e 0 3, i 3) ] (sl ~chunk:Chunk.Mint32 (lv "#a") 3 1);
         beside [ (sl ~chunk:int64 e 0 3, i 3) ] (sl e 3 1);
       ]);
  check "... and slices with another byte between them"
    (kept
       (beside
          [
            (sl e 0 1, i 1);
            (Single { chunk = int8u; value = SVint (lv "#a") }, i 1);
          ]
          (sl e 2 2)))

(* the cells of a run of two elements cut at every two places, put together
   again, and those of the node [rejoin] makes of it, branch by branch *)
let () =
  let same ~ranged chunk =
    let size = 2 * A.size chunk in
    let run_of_two = many ~ranged ~chunk (EList [ nth 0; nth 1 ]) in
    let cells t = run (N.cells t ~w:(i size) size) in
    let split t lo hi at =
      only (run (N.split t ~lo:(i lo) ~hi:(i hi) ~at:(i at)))
    in
    List.for_all
      (fun a ->
        List.for_all
          (fun b ->
            let left, rest = split run_of_two 0 size a in
            let mid, right = split rest a size b in
            let cut = beside [ (left, i a); (mid, i (b - a)) ] right in
            let whole = N.rejoin cut in
            List.sort_uniq compare (cells cut)
            = List.sort_uniq compare (cells whole)
            && ((a mod A.size chunk = 0 && b mod A.size chunk = 0)
               || whole != cut))
          (List.init (size - a - 1) (fun k -> a + 1 + k)))
      (List.init (size - 2) (fun k -> k + 1))
  in
  check "the same cells, at int32, ranged" (same ~ranged:true int32);
  check "the same cells, at int32, not ranged" (same ~ranged:false int32);
  check "the same cells, at int64, of integers or pointers"
    (same ~ranged:false int64)

(* what the readers answer *)
let () =
  let whole = many f in
  let left, right = only (run (N.split whole ~lo:(i 0) ~hi:(i 16) ~at:(i 3))) in
  let cut =
    only
      (run
         (Delayed.map
            (N.merge ~left ~lo:(i 0) ~mid:(i 3) ~right ~hi:(i 16))
            Result.ok))
  in
  check "an array of four, cut inside its first: one branch, its own elements"
    (run
       (N.consume Array cut ~lo:(i 0) ~hi:(i 16)
          ~ins:[ i 4; A.chunk_expr int32 ])
    = [
        Ok
          [
            Expr.list_cat
              (EList [ nth 0 ])
              (Expr.list_sub ~lst:f ~start:(i 1) ~size:(i 3));
          ];
      ]);
  let window = beside [ (sl (nth 0) 0 3, i 3) ] (sl (nth 0) 3 1) in
  let load t = run (N.load t ~lo:(i 0) ~hi:(i 4) ~chunk:int32) in
  check "a load of the element put together is a load of the element"
    (load window = load (one (nth 0)))

(* The three windows of CSE's RejoinWindowChecks.v that its rule must not read
   worse than before, at the port's nodes, and the shape of a window. [u] and [z]
   bytes of undefined and of zeros are symbolic widths. *)
let () =
  let ( + ) = Expr.Infix.( + ) in
  let u = lv "#u" and z = lv "#z" in
  let s0 = sl (nth 0) 0 3 and s1 = sl (nth 0) 3 1 in
  let rest = many (Expr.list_sub ~lst:f ~start:(i 1) ~size:(i 3)) in
  let merged left lwidth right : N.t = Merged { left; lwidth; right } in
  check "the runs behind, merged from the left: the shape stays"
    (N.rejoin (merged (merged (merged s0 (i 3) s1) (i 4) Undef) (i 4 + u) Zeros)
    = merged (merged (one (nth 0)) (i 4) Undef) (i 4 + u) Zeros);
  check "the runs merged onto the second piece: onto the element, in order"
    (N.rejoin (merged s0 (i 3) (merged (merged s1 (i 1) Undef) (i 1 + u) Zeros))
    = merged (merged (one (nth 0)) (i 4) Undef) (i 3 + (i 1 + u)) Zeros);
  check "the runs before"
    (N.rejoin (merged (merged Undef u (merged Zeros z s0)) (u + z + i 3) s1)
    = merged Undef u (merged Zeros z (one (nth 0))));
  (* window 1: the rule leaves two runs merged with each other, and the array is
     read with them *)
  let window =
    merged
      (merged s0 (i 3) (merged s1 (i 1) rest))
      (i 16) (merged Undef u Zeros)
  in
  let array t w count =
    run
      (Delayed.bind
         (Delayed.return
            ~learned:
              (List.concat_map
                 (fun w ->
                   Expr.Infix.[ i 0 < w; Expr.BinOp (w, IMod, i 4) == i 0 ])
                 [ u; z ])
            ())
         (fun () ->
           N.consume Array t ~lo:(i 0) ~hi:w ~ins:[ count; A.chunk_expr int32 ]))
  in
  check
    "window 1, two runs merged with each other: answers the array's elements"
    (match array window (i 16 + u + z) (i 4 + lv "#n") with
    | [ Ok [ Expr.NOp (LstCat, Expr.EList [ e ] :: _) ] ] -> e = nth 0
    | _ -> false);
  (* window 2: a pointer of one array beside another element's halves, which are
     of two values *)
  let p k = Expr.list_nth (lv "#g") k in
  let half e from = sl ~ranged:false ~chunk:int64 e from 4 in
  let mixed zeros =
    merged
      (one ~ranged:false ~chunk:int64 (p 0))
      (i 8)
      (merged (merged (half (p 1) 0) (i 4) (half (p 2) 4)) (i 8) zeros)
  in
  check "window 2, halves of two values: left as it is" (kept (mixed Zeros));
  (* window 3: the fragments of two pointers, cut between them, beside undefined
     bytes *)
  let loc = Expr.ALoc "$l_p" in
  let ptr o = Expr.EList [ loc; i o ] in
  let frags o =
    many ~ranged:false ~chunk:int8u
      (EList (List.init 8 (fun k -> Expr.EList [ loc; i Stdlib.((o * 8) + k) ])))
  in
  let buffer = merged (merged (frags 1) (i 8) (frags 2)) (i 16) (Undef : N.t) in
  check "window 3, a buffer of two pointers' fragments: left as it is, answers"
    (kept buffer
    && run
         (N.consume Array buffer ~lo:(i 0) ~hi:(i 24)
            ~ins:[ i 3; A.chunk_expr int64 ])
       = [ Ok [ Expr.EList [ ptr 1; ptr 2; Lit Undefined ] ] ])

(* one value that is no array's element: a pointer, an integer *)
let () =
  let ( + ) = Expr.Infix.( + ) in
  let pointer : N.t = Single { chunk = int64; value = Sptr ("$l_p", i 3) } in
  let integer : N.t = Single { chunk = int32; value = SVint (lv "#a") } in
  let cut t size at =
    let left, right =
      only (run (N.split t ~lo:(i 0) ~hi:(i size) ~at:(i at)))
    in
    beside [ (left, i at) ] right
  in
  check "a known pointer and a known integer, cut and put together"
    (N.rejoin (cut pointer 8 3) = pointer
    && N.rejoin (cut integer 4 1) = integer);
  check "a piece of an element beside a piece of the same integer stored alone"
    (let e = lv "#a" in
     N.rejoin
       (beside
          [ (sl ~ranged:false e 0 3, i 3) ]
          (N.slice integer ~from:3 ~len:1))
     = integer
     && N.rejoin (beside [ (sl e 0 3, i 3) ] (N.slice integer ~from:3 ~len:1))
        = one e);
  check "bytes of an integer beside a run of bytes of any length"
    (match
       run
         (N.consume Array
            (beside
               [ (N.slice integer ~from:1 ~len:3, i 3) ]
               (many ~chunk:int8u (lv "#g")))
            ~lo:(i 0)
            ~hi:(i 3 + lv "#n")
            ~ins:[ i 3 + lv "#n"; A.chunk_expr int8u ])
     with
    | [ Ok [ xs ] ] ->
        xs
        = Expr.list_cat
            (EList (List.init 3 (fun k -> A.byte_of (lv "#a") Stdlib.(k + 1))))
            (lv "#g")
    | _ -> false);
  check "a defined array over the bytes of an integer"
    (List.for_all Result.is_ok
       (run
          (N.consume Array
             (N.slice integer ~from:1 ~len:3)
             ~lo:(i 0) ~hi:(i 3)
             ~ins:[ i 3; A.chunk_expr int8u; N.defined_class_expr ])))

(* a float: one value where the bits agree *)
let () =
  let num f = Expr.Lit (Num f) in
  let single f : N.t = Single { chunk = Mfloat64; value = SVfloat (num f) } in
  let element f = one ~ranged:false ~chunk:Mfloat64 (num f) in
  let halves (a : N.t) (b : N.t) =
    beside [ (N.slice a ~from:0 ~len:4, i 4) ] (N.slice b ~from:4 ~len:4)
  in
  let joined a b = not (kept (halves a b)) in
  check "the halves of a float, stored alone or an element: the float"
    (N.rejoin (halves (single 2.5) (single 2.5)) = single 2.5
    && joined (element 2.5) (element 2.5)
    && joined (element 2.5) (single 2.5));
  check "... of 0.0 beside -0.0, which are equal: left as they are"
    (List.for_all
       (fun (a, b) -> not (joined a b))
       [
         (single 0., single (-0.));
         (single (-0.), single 0.);
         (element 0., element (-0.));
         (element 0., single (-0.));
         (single (-0.), element 0.);
       ]);
  check "... of -0.0, and of a NaN, which is not equal to itself: joined"
    (List.for_all
       (fun f ->
         joined (single f) (single f)
         && joined (element f) (element f)
         && joined (element f) (single f))
       [ -0.; nan ]);
  check "... of a double beside a float's, or of two terms: left as they are"
    (let f32 : N.t = Single { chunk = Mfloat32; value = SVsingle (num 2.5) } in
     let named x : N.t = Single { chunk = Mfloat64; value = SVfloat (lv x) } in
     kept
       (beside
          [ (N.slice (single 2.5) ~from:0 ~len:2, i 2) ]
          (N.slice f32 ~from:2 ~len:2))
     && kept (halves (named "#v") (named "#w"))
     && joined (named "#v") (named "#v"))

(* the bytes of one integer, read together: the integer, and not their sum *)
let () =
  let a = lv "#a" and b = lv "#n" in
  let whole = A.whole_of_bytes ~same:Expr.equal in
  let bytes = A.bytes_of_int a int32 in
  let again = List.map (fun x -> A.fmod x (Z.of_int 256)) bytes in
  let rec swapped : Expr.t -> Expr.t = function
    | BinOp (BinOp (x, IMod, m), IPlus, m') ->
        BinOp (m', IPlus, BinOp (swapped x, IMod, m))
    | BinOp (x, op, y) -> BinOp (swapped x, op, y)
    | e -> e
  in
  check "all the bytes of an integer, each read once more, or its sum swapped"
    (List.for_all
       (fun bs -> whole bs = Some a)
       [ bytes; again; List.map swapped bytes; List.map swapped again ]);
  check "... of an integer that is itself a byte of another"
    (List.for_all
       (fun k ->
         let e = A.byte_of a k in
         whole (A.bytes_of_int e int32) = Some e)
       [ 0; 1; 3 ]);
  check "... not in order, some of them, or with a byte of another"
    (let b0, b1, b2, b3 =
       match bytes with
       | [ b0; b1; b2; b3 ] -> (b0, b1, b2, b3)
       | _ -> assert false
     in
     List.for_all
       (fun bs -> whole bs = None)
       [
         [ b1; b0; b2; b3 ];
         [ b0; b1; b2; b2 ];
         [ b1; b2; b3 ];
         [ b0 ];
         [];
         [ A.byte_of b 0; b1; b2; b3 ];
         [ b0; b1; b2; A.byte_of b 3 ];
         [ b0; b1; Expr.zero_i; b3 ];
         [ Expr.Infix.(b0 + i 1); b1; b2; b3 ];
       ]);
  let decode t ch =
    run
      (Delayed.bind
         (Delayed.return
            ~learned:Expr.Infix.[ i (-2147483648) <= a; a < i 2147483648 ]
            ())
         (fun () -> N.load_read t ~w:(i (A.size ch)) ch))
  in
  let laid bs = many ~ranged:false ~chunk:int8u (EList bs) in
  check "a load at the integer's own chunk is the integer"
    (decode (laid bytes) int32 = [ Ok (N.RInt a) ]);
  check "... and its wrap at a chunk that may not hold it"
    (let ch = Chunk.Mint16unsigned in
     decode (laid (A.bytes_of_int a ch)) ch = [ Ok (N.RInt (A.wrap ch a)) ]);
  check "the wrap of an integer and the sum of its bytes are one number"
    (List.for_all
       (fun ch ->
         List.for_all
           (fun z ->
             let e = Expr.int_z z in
             Expr.equal (A.wrap ch e) (A.int_of_bytes (A.bytes_of_int e ch) ch))
           (List.concat_map
              (fun k ->
                let p = Z.shift_left Z.one k in
                Z.[ p; p - one; neg p; neg p - one; p + of_int 77 ])
              [ 0; 7; 8; 15; 16; 31; 32; 63; 64 ]))
       Chunk.[ Mint16signed; Mint16unsigned; Mint32; Mint64 ])

let () =
  Fmt.pr "%d checks, %d failures@." !checks !failures;
  if !failures > 0 then exit 1
