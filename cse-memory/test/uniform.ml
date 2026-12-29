(* [zeros] and [undef] consumed over content that is no run of them
   ([CompactNode.v] [suniform], [slist_is]): what the content shows, what is
   asked where it does not show it, in one answer and one decline, and what
   declines. *)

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
let zero = Expr.zero_i
let undef = Expr.Lit Undefined
let int8u = Chunk.Mint8unsigned
let int32 = Chunk.Mint32
let int64 = Chunk.Mint64
let float64 = Chunk.Mfloat64
let a = lv "#a"
let b = lv "#b"
let e = lv "#e"
let n = lv "#n"
let xs = lv "#xs"
let x = lv "#x"
let pointer = Expr.EList [ Expr.Lit (Loc "$l_p"); lv "#o" ]

let types =
  [
    ("#a", Type.IntType);
    ("#b", IntType);
    ("#lo", IntType);
    ("#n", IntType);
    ("#o", IntType);
    ("#xs", ListType);
    ("#x", NumberType);
  ]

let path facts =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, t) -> Engine.Type_env.update gamma x t) types;
  Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()

(* the branches of a consume of [pred] over the node, [w] bytes wide, each taken
   back as the engine takes it *)
let ask ?(facts = []) pred (node : N.t) w =
  let bs =
    let lo = lv "#lo" in
    let hi = Expr.Infix.(lo + w) in
    Delayed.resolve ~curr_pc:(path facts)
      (N.consume pred node ~lo ~hi ~ins:[ hi ])
  in
  List.iter (fun b -> ignore (Pc.to_gpc (Branch.pc b))) bs;
  bs

let is_answer b = Branch.value b = Ok []
let entailed b fact = Monadic.FOSolver.check_entailment ~pc:(Branch.pc b) fact

(* one path with an answer, on which nothing is learned: nothing was asked *)
let shown ?(facts = []) name pred node w =
  let before = Expr.Set.cardinal (path facts).Pc.learned in
  check name
    (match ask ~facts pred node w with
    | [ b ] ->
        is_answer b && Expr.Set.cardinal (Branch.pc b).Pc.learned = before
    | _ -> false)

(* one path with an answer *)
let holds ?facts name pred node w =
  check name
    (match ask ?facts pred node w with
    | [ b ] -> is_answer b
    | _ -> false)

let declines ?facts name pred node w =
  check name
    (match ask ?facts pred node w with
    | [ b ] -> not (is_answer b)
    | _ -> false)

(* [cases] answers, on whose paths each of [facts_of_answer] holds, and as many
   declines, on whose paths they do not hold together *)
let asks ?facts ?(cases = 1) name pred node w facts_of_answer =
  let yes, no = List.partition is_answer (ask ?facts pred node w) in
  let failing = Expr.Infix.not (Expr.conjunct facts_of_answer) in
  check name
    (List.length yes = cases
    && List.length no = cases
    && List.for_all (fun b -> List.for_all (entailed b) facts_of_answer) yes
    && List.for_all (fun b -> entailed b failing) no)

let many ?(ranged = false) ?(defined = false) chunk values : N.t =
  Array { chunk; values; ranged; defined }

let written ?ranged chunk es = many ?ranged chunk (EList es)
let byte ?ranged e = written ?ranged int8u [ e ]
let cat l = Expr.NOp (LstCat, l)
let repeat e k = Expr.BinOp (e, LstRepeat, k)
let is e v = Expr.Infix.(e == v)
let zeros : N.t = Zeros
let undefs : N.t = Undef

(* the node [middle], one byte wide, with [side] on both sides, eight bytes *)
let between (side : N.t) middle : N.t =
  Merged
    {
      left = side;
      lwidth = i 3;
      right = Merged { left = middle; lwidth = i 1; right = side };
    }

let slice ?(ranged = true) ?(chunk = int32) e from len : N.t =
  N.slice (written ~ranged chunk [ e ]) ~from ~len

(* a run asked for itself, and for the other *)
let () =
  shown "zeros of a run of zeros" Zeros zeros n;
  shown "undef of a run of undefined" Hole undefs n;
  declines "zeros of undefined" Zeros undefs n;
  declines "undef of zeros" Hole zeros n

(* content that shows what it is *)
let () =
  shown "a zero byte between zeros" Zeros (between zeros (byte zero)) (i 8);
  shown "an undefined byte between undefined" Hole
    (between undefs (byte undef))
    (i 8);
  shown "a written list of zeros" Zeros
    (written int32 [ zero; zero; zero ])
    (i 12);
  shown "a list of undefined values" Hole
    (many ~ranged:true int8u (Lit (LList [ Undefined; Undefined ])))
    (i 2);
  shown "a repeat of zero" Zeros (many ~ranged:true int8u (repeat zero n)) n;
  shown "a repeat of zero joined with a zero" Zeros
    (many ~ranged:true int8u (cat [ repeat zero n; EList [ zero ] ]))
    Expr.Infix.(n + i 1);
  shown "a part of a repeat of undefined" Hole
    (many ~ranged:true int8u (LstSub (repeat undef (i 500), a, n)))
    n;
  shown "a stored null pointer" Zeros
    (Single { chunk = int64; value = SVlong zero })
    (i 8);
  shown "an undefined float" Hole (written float64 [ undef ]) (i 8)

(* content that shows that it is another *)
let () =
  declines "one byte of 7 between zeros" Zeros
    (between zeros (byte (i 7)))
    (i 8);
  declines "an undefined byte between zeros" Zeros (between zeros undefs) (i 8);
  declines "a zero byte between undefined" Hole
    (between undefs (byte zero))
    (i 8);
  declines "a variable and a 7" Zeros
    (written ~ranged:true int32 [ e; i 7 ])
    (i 8);
  declines "a pointer" Zeros (written int64 [ pointer ]) (i 8);
  declines "a pointer, asked to be undefined" Hole
    (written int64 [ pointer ])
    (i 8);
  declines "an integer, asked to be undefined" Hole
    (Single { chunk = int32; value = SVint a })
    (i 4);
  declines "a list of defined integers" Hole
    (many ~ranged:true ~defined:true int32 xs)
    n;
  declines "a part of a defined integer" Hole
    (N.slice
       (Array
          { chunk = int32; values = EList [ e ]; ranged = true; defined = true })
       ~from:1 ~len:2)
    (i 2)

(* floats: 0.0 equals -0.0, whose last byte is not zero, and the cells of a
   float are not the bytes it has *)
let () =
  let float e : N.t = Single { chunk = float64; value = SVfloat e } in
  declines "the float 0.0, as zeros" Zeros (float (Lit (Num 0.))) (i 8);
  declines "the float -0.0, as zeros" Zeros (float (Lit (Num (-0.)))) (i 8);
  declines "a float that equals 0.0, as zeros" Zeros
    ~facts:[ is x (Expr.Lit (Num 0.)) ]
    (float x) (i 8);
  declines "a part of a float, as undefined" Hole
    (N.slice (float x) ~from:0 ~len:4)
    (i 4);
  asks "a part of an element at a float chunk, as undefined" Hole
    (slice ~ranged:false ~chunk:float64 e 0 4)
    (i 4)
    [ is e undef ];
  declines "a part of a float, as zeros" Zeros
    (N.slice (float x) ~from:0 ~len:4)
    (i 4)

(* one condition, however many pieces it comes from. An integer that may be out
   of its chunk's range is read in two cases, as itself and as its wrap. *)
let () =
  let in_byte e = Expr.Infix.[ zero <= e; e < i 256 ] in
  asks "a variable byte between zeros" Zeros ~facts:(in_byte a)
    (between zeros (byte a))
    (i 8)
    [ is a zero ];
  asks ~cases:2 "a byte that may be out of range, by its wrap" Zeros
    (between zeros (byte a))
    (i 8)
    [ Expr.Infix.(A.fmod a (Z.of_int 256) == zero) ];
  holds "a byte of 256, which a store wraps" Zeros
    ~facts:[ is a (i 256) ]
    (between zeros (byte a))
    (i 8);
  asks "two variables in two pieces" Zeros
    ~facts:(in_byte a @ in_byte b)
    (Merged { left = byte a; lwidth = i 1; right = between zeros (byte b) })
    (i 9)
    [ is a zero; is b zero ];
  asks "an element that may be undefined, as undefined" Hole
    (written ~ranged:true int32 [ e ])
    (i 4)
    [ is e undef ];
  asks "an element that may be a pointer" Zeros (written int64 [ e ]) (i 8)
    [ is e zero ];
  asks "a repeat of zero joined with a variable" Zeros ~facts:(in_byte a)
    (many ~ranged:true int8u (cat [ repeat zero n; EList [ a ] ]))
    Expr.Infix.(n + i 1)
    [ is a zero ];
  holds "a variable that the path says is zero" Zeros
    ~facts:[ is a zero ]
    (written int32 [ a ]) (i 4);
  declines "a variable that the path says is not" Zeros
    ~facts:[ is a (i 7) ]
    (written int32 [ a ]) (i 4)

(* a part of a value is asked for its own bytes *)
let () =
  let int = Expr.Infix.[ i (-2147483648) <= a; a < i 2147483648 ] in
  holds "the upper bytes of a small integer" Zeros
    ~facts:Expr.Infix.[ zero <= a; a < i 256 ]
    (slice a 1 3) (i 3);
  asks "the lowest byte of an integer" Zeros ~facts:int (slice a 0 1) (i 1)
    [ Expr.Infix.(A.fmod a (Z.of_int 256) == zero) ];
  declines "a part of a pointer" Zeros
    (slice ~ranged:false ~chunk:int64 pointer 0 3)
    (i 3)

(* a list that is a variable, of a known and of an unknown count *)
let () =
  let list = many ~ranged:true int32 xs in
  let length k = is (Expr.list_length xs) k in
  let every v k =
    Expr.Infix.(
      forall
        [ ("#k", Some Type.IntType) ]
        ((zero <= lv "#k" && lv "#k" < k)
        ==> (Expr.list_nth_e xs (lv "#k") == v)))
  in
  let w = Expr.Infix.(i 4 * n) in
  let counted = [ length n; Expr.Infix.(zero < n) ] in
  asks "a list of four" Zeros
    ~facts:[ length (i 4) ]
    list (i 16)
    (List.init 4 (fun k -> is (Expr.list_nth xs k) zero));
  asks "a list of four, as undefined" Hole
    ~facts:[ length (i 4) ]
    list (i 16)
    (List.init 4 (fun k -> is (Expr.list_nth xs k) undef));
  asks "a list of n" Zeros ~facts:counted list w [ is xs (repeat zero n) ];
  holds "a list of n that is a repeat of zero" Zeros
    ~facts:(is xs (repeat zero n) :: counted)
    list w;
  holds "a list of n, every element of which is zero" Zeros
    ~facts:(every zero n :: counted) list w;
  holds "a list of n, every element of which is undefined" Hole
    ~facts:(every undef n :: counted) list w;
  holds "a list of two hundred, every element of which is zero" Zeros
    ~facts:[ length (i 200); every zero (i 200) ]
    list (i 800);
  declines "a list of n with a 7" Zeros
    ~facts:(is (Expr.list_nth xs 0) (i 7) :: counted)
    list w

let () =
  if !failures = 0 then Fmt.pr "@.%d passed.@." !checks
  else (
    Fmt.pr "@.%d failed of %d.@." !failures !checks;
    exit 1)
