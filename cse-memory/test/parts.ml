(* A part of a value as a resource ([CompactNode.v] [part_rm]): what a produce
   builds, what a consume answers and what it declines, at the node. *)

open Gil_syntax
open Monadic
module N = Cse_memory.Cse_states.PointerNode
module Sigs = Cse_memory.Cse_states.Sigs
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
let float64 = Chunk.Mfloat64
let loc l = Expr.Lit (Loc l)
let ptr l o = Expr.EList [ loc l; o ]
let p = ptr "$l_p" (lv "#o")
let q = ptr "$l_q" (lv "#o'")
let long e = Expr.EList [ Expr.string "long"; e ]
let elem = [ Expr.EList [ Expr.string "elem" ] ]
let undef = Expr.Lit Undefined

let types =
  [
    ("#o", Type.IntType);
    ("#o'", IntType);
    ("#a", IntType);
    ("#k", IntType);
    ("#v", ListType);
    ("#xs", ListType);
  ]

let run ?(facts = []) d =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, t) -> Engine.Type_env.update gamma x t) types;
  let pfs = Engine.PFS.of_list facts in
  let curr_pc = Pc.make ~pfs ~gamma ~matching:false () in
  List.map Branch.value (Delayed.resolve ~curr_pc d)

let ins ?(cls = []) chunk from upto =
  (A.chunk_expr chunk :: [ i from; i upto ]) @ cls

(* the node of a part, which starts at its own first byte *)
let part ?cls ?(chunk = int64) from upto v =
  Delayed.map
    (N.produce Part ~lo:(i from) ~ins:(ins ?cls chunk from upto) ~outs:[ v ])
    fst

let ask ?cls ?(chunk = int64) from upto n =
  N.consume Part n ~lo:(i from) ~hi:(i upto) ~ins:(ins ?cls chunk from upto)

let whole ?(chunk = int64) n =
  N.consume Single n ~lo:(i 0)
    ~hi:(i (A.size chunk))
    ~ins:[ A.chunk_expr chunk ]

let beside left lwidth right : N.t = Merged { left; lwidth = i lwidth; right }
let open_ = Delayed.bind
let answers vs = List.map (fun v -> Ok [ v ]) vs

let declines = function
  | [ Error _ ] -> true
  | _ -> false

let refused d =
  match run (d ()) with
  | _ -> false
  | exception Failure _ -> true

let pointer from upto v =
  N.slice (Single { chunk = int64; value = v }) ~from ~len:(upto - from)

let sp : Cse_memory.SVal.t = Sptr ("$l_p", lv "#o")
let sq : Cse_memory.SVal.t = Sptr ("$l_q", lv "#o'")

(* the produce *)
let () =
  check "a part of a pointer: a slice of it"
    (run (part 3 8 p) = [ pointer 3 8 sp ]);
  check "its end: where it starts, and its bytes"
    (run
       (Delayed.map
          (N.produce Part ~lo:(lv "#a") ~ins:(ins int64 3 8) ~outs:[ p ])
          snd)
    = [ Expr.Infix.(lv "#a" + i 5) ]);
  check "a part that is all of the value: the value"
    (run (part 0 8 p) = [ Single { chunk = int64; value = sp } ]);
  check "a part of undefined: undefined bytes" (run (part 3 8 undef) = [ Undef ]);
  check "bounds out of the value, in the wrong order or equal: refused"
    (List.for_all
       (fun (a, b) -> refused (fun () -> part a b p))
       [ (0, 9); (5, 3); (3, 3); (-1, 2) ]);
  check "a bound that is a variable: refused"
    (refused (fun () ->
         N.produce Part ~lo:(i 0)
           ~ins:[ A.chunk_expr int64; i 0; lv "#k" ]
           ~outs:[ p ]));
  check "a part of a float: a slice of it"
    (run (part ~chunk:float64 0 3 (EList [ Expr.string "float"; Lit (Num 1.) ]))
    = [
        Sliced
          {
            base = Single { chunk = float64; value = SVfloat (Lit (Num 1.)) };
            from = 0;
            len = 3;
          };
      ])

(* the consume *)
let () =
  check "a part, given and taken: the pointer"
    (run (open_ (part 3 8 p) (ask 3 8)) = answers [ p ]);
  check "of an integer: the integer"
    (run (open_ (part 3 8 (long (lv "#a"))) (ask 3 8))
    = answers [ long (lv "#a") ]);
  check "of undefined: undefined"
    (run (open_ (part 3 8 undef) (ask 3 8)) = answers [ undef ]);
  let kinds d =
    List.map
      (function
        | Ok [ Expr.EList [ Lit (String s); _ ] ] -> s
        | Ok [ Expr.EList _ ] -> "a pointer"
        | Ok [ Expr.Lit Undefined ] -> "undefined"
        | _ -> "?")
      (run d)
  in
  check "a value that may be of any kind: the answers that all of it gives"
    (let all = N.produce Single ~lo:(i 0) ~ins:[ A.chunk_expr int64 ] in
     let answers = kinds (open_ (part 3 8 (lv "#v")) (ask 3 8)) in
     answers = kinds (open_ (all ~outs:[ lv "#v" ]) (fun (n, _) -> whole n))
     && List.for_all
          (fun k -> List.mem k answers)
          [ "a pointer"; "long"; "undefined" ]);
  check "other bytes than are held: declined"
    (List.for_all
       (fun (a, b) -> declines (run (open_ (part 0 3 p) (ask a b))))
       [ (1, 4); (3, 6); (5, 8) ]);
  check "the same bytes of a value at another chunk: declined"
    (declines (run (open_ (part 0 3 p) (ask ~chunk:int32 0 3))));
  check "a slice asked for as a whole value at its own bytes: its bytes"
    (match run (open_ (part 0 4 (long (lv "#a"))) (ask ~chunk:int32 0 4)) with
    | [ Ok [ EList [ Lit (String "int"); _ ] ] ] -> true
    | _ -> false);
  check "bytes 1 to 3 of an int that is the high half of a long"
    (match
       run
         (N.consume Part
            (pointer 5 7 (SVlong (lv "#a")))
            ~lo:(i 5) ~hi:(i 7) ~ins:(ins int32 1 3))
     with
    | [ Ok [ EList [ Lit (String "int"); _ ] ] ] -> true
    | _ -> false)

(* parts side by side *)
let () =
  let two ?cls ?chunk a b size at =
    open_ (part ?cls ?chunk 0 at a) (fun l ->
        Delayed.map (part ?cls ?chunk at size b) (fun r -> beside l at r))
  in
  check "two parts of one pointer: the pointer"
    (run (open_ (two p p 8 3) (fun n -> whole (N.rejoin n))) = answers [ p ]);
  check "... and bytes 1 to 6 of it"
    (run
       (open_ (two p p 8 3) (fun n ->
            open_
              (N.split n ~lo:(i 0) ~hi:(i 8) ~at:(i 1))
              (function
                | Error _ -> Delayed.return (Ok [])
                | Ok (_, n) ->
                    open_
                      (N.split n ~lo:(i 1) ~hi:(i 8) ~at:(i 6))
                      (function
                        | Error _ -> Delayed.return (Ok [])
                        | Ok (n, _) -> ask 1 6 n))))
    = answers [ p ]);
  check "two parts of two pointers: the pointer, where they are one"
    (run
       ~facts:Expr.Infix.[ lv "#o" == lv "#o'"; loc "$l_p" == loc "$l_p" ]
       (open_ (two p (ptr "$l_p" (lv "#o'")) 8 3) whole)
    = answers [ p ]);
  check "... and not where they are two: declined"
    (declines (run (whole (beside (pointer 0 3 sp) 3 (pointer 3 8 sq)))));
  check "... and a longer part of the two: declined"
    (declines
       (run
          (open_ (two p q 8 3) (fun n ->
               open_
                 (N.split n ~lo:(i 0) ~hi:(i 8) ~at:(i 4))
                 (function
                   | Ok (n, _) -> ask 0 4 n
                   | Error _ -> Delayed.return (Ok []))))));
  check "fragments that are listed and not all of the pointer: declined"
    (declines
       (run
          (ask 0 3
             (Array
                {
                  chunk = int8u;
                  values =
                    EList
                      (List.init 3 (fun k ->
                           ptr "$l_p" Expr.Infix.((lv "#o" * i 8) + i k)));
                  ranged = false;
                  defined = false;
                }))))

(* an element, whose kind is not known *)
let () =
  let e = Expr.list_nth (lv "#xs") 1 in
  check "a part of an element: one branch, given and taken"
    (run (open_ (part ~cls:elem 1 8 e) (ask ~cls:elem 1 8)) = answers [ e ]);
  check "the value of the same part: a branch for each kind"
    (let bs = run (open_ (part ~cls:elem 1 8 e) (ask 1 8)) in
     List.length bs = 3 && List.for_all Result.is_ok bs);
  (* the two forms of one resource, a value and a marked element *)
  let n = lv "#a" in
  let int e = Expr.EList [ Expr.string "int"; e ] in
  let ranged = Expr.Infix.[ i (-2147483648) <= n; n <= i 2147483647 ] in
  let given_value_asked ?cls v =
    run ~facts:ranged
      (open_ (part ~chunk:int32 1 3 v) (ask ?cls ~chunk:int32 1 3))
  in
  check "given as a value, asked as an element: the number"
    (given_value_asked ~cls:elem (int n) = answers [ n ]);
  check "... of a pointer: the pair"
    (run (open_ (part 1 8 p) (ask ~cls:elem 1 8)) = answers [ p ]);
  check "... of undefined: undefined"
    (given_value_asked ~cls:elem undef = answers [ undef ]);
  check "given as an element, asked as a value: the integer, or undefined"
    (run ~facts:ranged
       (open_ (part ~cls:elem ~chunk:int32 1 3 n) (ask ~chunk:int32 1 3))
    = answers [ int n ]);
  check "given either way, asked at other bytes: declined"
    (declines
       (run
          (open_
             (part ~chunk:int32 1 3 (int n))
             (ask ~cls:elem ~chunk:int32 2 4)))
    && declines
         (run
            (open_ (part ~cls:elem ~chunk:int32 1 3 n) (ask ~chunk:int32 0 2)))
    );
  check "a class list that is none of a part's: refused, and declined"
    (List.for_all
       (fun c ->
         refused (fun () -> part ~cls:[ c ] 1 8 e)
         && declines (run (open_ (part ~cls:elem 1 8 e) (ask ~cls:[ c ] 1 8))))
       [ N.fragment_class_expr; N.defined_class_expr ])

let () =
  Fmt.pr "%d checks, %d failures@." !checks !failures;
  if !failures > 0 then exit 1
