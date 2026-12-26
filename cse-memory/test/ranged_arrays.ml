(* A specification's array at an integer chunk holds undefined values and
   integers in the chunk's range, and integers in range alone where it is in
   the class {{ "int" }}: the answers of the node layer, and of the block tree
   over it, for such an array produced, read, stored into, consumed, cut,
   merged and exported, and for the values a program stores; and, for an array
   of the class {{ "ptr" }}, a pointer's fragments. Every branch is resolved with
   the solver and taken back as the engine takes it ([Pc.to_gpc]). With [-show]
   the answers are printed instead of checked. *)

open Gil_syntax
open Monadic
module N = Cse_memory.Cse_states.PointerNode
module B = Cse_memory.Cse_states.BlockTree.Make_unsealed (N)
module SV = Cse_memory.MonadicSVal
module Chunk = Cse_memory.Chunk
module A = Cse_memory.Cse_states.ByteArith

let show_mode = Array.exists (String.equal "-show") Sys.argv
let failures = ref 0
let checks = ref 0

let check name expected actual =
  incr checks;
  if show_mode then Fmt.pr "%s@.  %s@." name actual
  else if String.equal expected actual then Fmt.pr "PASS %s@." name
  else (
    incr failures;
    Fmt.pr "FAIL %s@.  expected: %s@.  actual:   %s@." name expected actual)

let i = Expr.int
let lv x = Expr.LVar x
let str = Expr.string
let int_v e = Expr.EList [ str "int"; e ]
let int8u = Chunk.Mint8unsigned
let int32 = Chunk.Mint32
let int64 = Chunk.Mint64

(* the branches of [d] from a path holding [pfs] and the types [types], each
   taken back with [Pc.to_gpc] *)
let run ?(pfs = []) ?(types = []) d =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, t) -> Engine.Type_env.update gamma x t) types;
  let curr_pc =
    Pc.make ~pfs:(Engine.PFS.of_list pfs) ~gamma ~matching:false ()
  in
  let bs = Delayed.resolve ~curr_pc d in
  List.iter (fun b -> ignore (Pc.to_gpc (Branch.pc b))) bs;
  bs

(* Gillian's printer on one line, integers without their [i] suffix *)
let normalise s =
  let s =
    String.map
      (function
        | '\n' -> ' '
        | c -> c)
      s
  in
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let is_digit c = c >= '0' && c <= '9' in
  let is_word c =
    is_digit c || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
  in
  String.iteri
    (fun k c ->
      if c = ' ' && k > 0 && s.[k - 1] = ' ' then ()
      else if
        c = 'i' && k > 0
        && is_digit s.[k - 1]
        && (k + 1 >= n || not (is_word s.[k + 1]))
      then ()
      else Buffer.add_char b c)
    s;
  Buffer.contents b

let e_str e = normalise (Fmt.str "%a" Expr.pp e)
let node_str n = normalise (Fmt.str "%a" N.pp n)
let count bs = string_of_int (List.length bs)

(* the answers of every branch, sorted, so that the order the solver explores
   them in does not matter *)
let answers f bs =
  List.map (fun b -> f (Branch.value b)) bs
  |> List.sort compare |> String.concat " | "

let outs bs =
  answers
    (function
      | Ok vs -> String.concat ", " (List.map e_str vs)
      | Error _ -> "declines")
    bs

(* whether there is a branch of [d] and every one entails [goal] of its
   answer *)
let all_entail ?pfs ?types d goal =
  let bs =
    run ?pfs ?types
      (Delayed.bind d (function
        | Ok v -> Delayed.entails [] (goal v)
        | Error _ -> Delayed.return false))
  in
  string_of_bool (bs <> [] && List.for_all Branch.value bs)

(* the node a produce of [count] elements [xs] at [ch] builds, alone *)
let produced ?pfs ?types ch count xs =
  match
    run ?pfs ?types
      (N.produce Array ~lo:(i 0) ~ins:[ count; A.chunk_expr ch ] ~outs:[ xs ])
  with
  | [ b ] -> fst (Branch.value b)
  | bs -> failwith (Fmt.str "produce: %d branches" (List.length bs))

(* block steps, each on the state the previous one left; a step answers what
   it read *)
let ( >>> ) d step =
  Delayed.bind d (function
    | Ok (s, _) -> step s
    | Error e -> Delayed.return (Error e))

let start = Delayed.return (Ok (B.empty (), []))

let prod_array ?(cls = []) ~ofs ~count ch xs s =
  Delayed.map
    (B.produce (B.Node_pred Array) s
       ([ ofs; count; A.chunk_expr ch ] @ cls @ [ xs ]))
    (fun s -> Ok (s, []))

let load ch ofs s =
  Delayed.map (B.load s ~chunk:ch ~ofs) (function
    | Ok (s, v) -> Ok (s, [ v ])
    | Error e -> Error e)

let store ch ofs v s =
  Delayed.map (B.store s ~chunk:ch ~ofs ~value:v) (function
    | Ok s -> Ok (s, [])
    | Error e -> Error e)

let cons_array ?(cls = []) ~ofs ~count ch s =
  B.consume (B.Node_pred Array) s ([ ofs; count; A.chunk_expr ch ] @ cls)

let int_class = [ N.defined_class_expr ]
let ptr_class = [ N.fragment_class_expr ]

(* the one value the last step of a chain answered *)
let last d =
  Delayed.map d (function
    | Ok (_, [ v ]) -> Ok v
    | Ok _ -> failwith "not one value"
    | Error e -> Error e)

let reads bs =
  answers
    (function
      | Ok v -> e_str v
      | Error _ -> "fails")
    bs

open Expr.Infix

let typed_int e = Expr.typeof e == Expr.type_ IntType

(* the answer is [elem] as an [int], typed and in the chunk's range *)
let typed_in_range ch elem v =
  v == int_v elem && typed_int elem && A.in_range ch elem

(* the same, or [elem] undefined and read as undefined *)
let undef_or_in_range ch elem v =
  (v == Expr.Lit Undefined && elem == Expr.Lit Undefined)
  || typed_in_range ch elem v

(* reading an element of a specification's array of symbolic count, at an
   index the path puts strictly inside it, so that the tree's frame takes one
   branch *)
let () =
  let n = lv "#n" and k = lv "#k" in
  let pfs = [ i 0 < k; k + i 1 < n ] in
  let types =
    [
      ("#xs", Type.ListType);
      ("#zs", Type.ListType);
      ("#ls", Type.ListType);
      ("#n", Type.IntType);
      ("#k", Type.IntType);
    ]
  in
  let byte_read ?cls () =
    last
      (start
      >>> prod_array ?cls ~ofs:(i 0) ~count:n int8u (lv "#xs")
      >>> load int8u k)
  in
  check
    "a char array of symbolic count, a byte loaded at #k: branches (undefined, \
     or a byte)"
    "2"
    (count (run ~pfs ~types (byte_read ())));
  check "... the byte, undefined, or typed and in [0, 256)" "true"
    (all_entail ~pfs ~types (byte_read ())
       (undef_or_in_range int8u (Expr.list_nth_e (lv "#xs") k)));
  check "the same array in the class {{ \"int\" }}: branches" "1"
    (count (run ~pfs ~types (byte_read ~cls:int_class ())));
  check "... the byte, typed and in [0, 256)" "true"
    (all_entail ~pfs ~types
       (byte_read ~cls:int_class ())
       (typed_in_range int8u (Expr.list_nth_e (lv "#xs") k)));
  let int_read ?cls () =
    last
      (start
      >>> prod_array ?cls ~ofs:(i 0) ~count:n int32 (lv "#zs")
      >>> load int32 (i 4 * k))
  in
  check
    "an int array of symbolic count, an element loaded at 4 * #k: branches \
     (undefined, or an int)"
    "2"
    (count (run ~pfs ~types (int_read ())));
  check "... the element, undefined, or typed and in [-2^31, 2^31)" "true"
    (all_entail ~pfs ~types (int_read ())
       (undef_or_in_range int32 (Expr.list_nth_e (lv "#zs") k)));
  check "the same array in the class {{ \"int\" }}: branches" "1"
    (count (run ~pfs ~types (int_read ~cls:int_class ())));
  check "... the element, typed and in [-2^31, 2^31)" "true"
    (all_entail ~pfs ~types
       (int_read ~cls:int_class ())
       (typed_in_range int32 (Expr.list_nth_e (lv "#zs") k)));
  let long_read =
    last
      (start
      >>> prod_array ~ofs:(i 0) ~count:n int64 (lv "#ls")
      >>> load int64 (i 8 * k))
  in
  check
    "a long array of symbolic count, an element loaded at 8 * #k: branches \
     (undefined, or its kind is tested)"
    "4"
    (count (run ~pfs ~types long_read));
  (* the be16 shape: two bytes of a cursor read at int16 *)
  let be16 ?cls () =
    start
    >>> prod_array ?cls ~ofs:(i 0) ~count:(i 2) int8u (lv "#xs")
    >>> load Mint16unsigned (i 0)
  in
  check
    "two bytes of a char array loaded at int16unsigned: branches (each \
     undefined, or a byte)"
    "4"
    (count (run ~types (be16 ())));
  check "the same in the class {{ \"int\" }}: branches" "1"
    (count (run ~types (be16 ~cls:int_class ())))

(* a consume gives the list back *)
let () =
  let n = lv "#n" and k = lv "#k" in
  let pfs = [ i 0 < k; k + i 1 < n ] in
  let types =
    [ ("#xs", Type.ListType); ("#n", Type.IntType); ("#k", Type.IntType) ]
  in
  let whole = cons_array ~ofs:(i 0) ~count:n int8u in
  check "a char array produced, then consumed whole" "#xs"
    (outs
       (run ~pfs ~types
          (Delayed.map
             (start
             >>> prod_array ~ofs:(i 0) ~count:n int8u (lv "#xs")
             >>> whole)
             (Result.map snd))));
  let after_load =
    start
    >>> prod_array ~ofs:(i 0) ~count:n int8u (lv "#xs")
    >>> load int8u k >>> whole
  in
  check
    "... with a byte loaded at #k first: branches (the byte undefined, or not)"
    "2"
    (count (run ~pfs ~types after_load));
  check "... the list consumed is #xs" "true"
    (all_entail ~pfs ~types
       (Delayed.map after_load (Result.map (fun (_, vs) -> List.hd vs)))
       (fun v -> v == lv "#xs"))

(* a store into the array, then reads *)
let () =
  let n = lv "#n" and v = lv "#v" and w = lv "#w" in
  let types =
    [
      ("#xs", Type.ListType);
      ("#n", Type.IntType);
      ("#v", Type.IntType);
      ("#w", Type.IntType);
    ]
  in
  let pfs = [ i 8 < n; i 0 <= v; v < i 256 ] in
  let stored value =
    start
    >>> prod_array ~ofs:(i 0) ~count:n int8u (lv "#xs")
    >>> store int8u (i 3) (int_v value)
  in
  check "a byte #v in [0, 256) stored at 3, then loaded at 3"
    "{{ \"int\", #v }}"
    (reads (run ~pfs ~types (last (stored v >>> load int8u (i 3)))));
  let at5 = last (stored v >>> load int8u (i 5)) in
  check "... the byte at 5 loaded after the store: branches (undefined, or not)"
    "2"
    (count (run ~pfs ~types at5));
  check "... it is element 5 of #xs, undefined, or typed and in [0, 256)" "true"
    (all_entail ~pfs ~types at5
       (undef_or_in_range int8u (Expr.list_nth_e (lv "#xs") (i 5))));
  let consumed value = stored value >>> cons_array ~ofs:(i 0) ~count:n int8u in
  let third_of d =
    Delayed.map d
      (Result.map (fun (_, vs) -> Expr.list_nth_e (List.hd vs) (i 3)))
  in
  check "... the whole array consumed after the store: branches" "1"
    (count (run ~pfs ~types (consumed v)));
  check "... its element 3 is #v" "true"
    (all_entail ~pfs ~types (third_of (consumed v)) (fun e -> e == v));
  check "a value #w of no known range stored at 3, the array consumed: branches"
    "2"
    (count (run ~pfs ~types (consumed w)));
  check "... its element 3 is the byte #w holds" "true"
    (all_entail ~pfs ~types
       (third_of (consumed w))
       (fun e -> e == A.wrap int8u w));
  check "memset's -1 stored at 3, the array consumed: its element 3 is 255"
    "true"
    (all_entail ~pfs ~types
       (third_of (consumed (i (-1))))
       (fun e -> e == i 255))

(* zeros of symbolic width with a byte stored into them, as a calloc'd buffer
   written to, consumed as a char array *)
let () =
  let n = lv "#n" and v = lv "#v" in
  let types = [ ("#n", Type.IntType); ("#v", Type.IntType) ] in
  let pfs = [ i 8 < n; i 0 <= v; v < i 256 ] in
  let consumed =
    start
    >>> (fun s ->
    Delayed.map
      (B.produce (B.Node_pred Zeros) s [ i 0; n ])
      (fun s -> Ok (s, [])))
    >>> store int8u (i 3) (int_v v)
    >>> cons_array ~ofs:(i 0) ~count:n int8u
  in
  check "zeros of symbolic width, a byte #v stored at 3, consumed: branches" "1"
    (count (run ~pfs ~types consumed));
  check "... the list's element 3 is #v and element 4 is 0" "true"
    (all_entail ~pfs ~types
       (Delayed.map consumed (Result.map (fun (_, vs) -> List.hd vs)))
       (fun l ->
         Expr.list_nth_e l (i 3) == v
         && Expr.list_nth_e l (i 4) == i 0
         && Expr.list_length l == n))

(* a consume over values the program stored: what a load at the chunk reads *)
let () =
  let stored v = N.Single { chunk = int8u; value = SV.SVint v } in
  let consume_bytes ?pfs ?types node w =
    run ?pfs ?types
      (N.consume Array node ~lo:(i 0) ~hi:(i w)
         ~ins:[ i w; A.chunk_expr int8u ])
  in
  check "a stored 300 consumed as a byte array" "{{ 44 }}"
    (outs (consume_bytes (stored (i 300)) 1));
  check "a stored #v in [0, 256) consumed as a byte array" "{{ #v }}"
    (outs
       (consume_bytes
          ~pfs:[ i 0 <= lv "#v"; lv "#v" < i 256 ]
          ~types:[ ("#v", Type.IntType) ]
          (stored (lv "#v"))
          1));
  check "a stored #v of no known range consumed as a byte array: branches" "2"
    (count (consume_bytes ~types:[ ("#v", Type.IntType) ] (stored (lv "#v")) 1));
  let ptr = N.Single { chunk = int64; value = SV.Sptr ("$l_b", lv "#po") } in
  check "a char array consumed over a pointer's bytes" "declines"
    (outs
       (run
          ~types:[ ("#po", Type.IntType) ]
          (N.consume Array ptr ~lo:(i 0) ~hi:(i 8)
             ~ins:[ i 8; A.chunk_expr int8u ])))

(* a merge beside a specification's array, and a cut of one *)
let () =
  let types = [ ("#xs", Type.ListType); ("#v", Type.IntType) ] in
  let run_ = produced ~types int8u (i 2) (lv "#xs") in
  let merged right =
    run ~types (N.merge ~left:run_ ~lo:(i 0) ~mid:(i 2) ~right ~hi:(i 3))
  in
  check "a char array and a stored 7, merged"
    "(l+ (#xs, {{ 7 }}) : many int8unsigned, ranged)"
    (answers node_str
       (merged (N.Single { chunk = int8u; value = SV.SVint (i 7) })));
  check "a char array and a stored #v, merged"
    "[(#xs : many int8unsigned, ranged) |2| (Int(#v) : int8unsigned)]"
    (answers node_str
       (merged (N.Single { chunk = int8u; value = SV.SVint (lv "#v") })));
  check "a char array and zeros, merged"
    "(l+ (#xs, {{ 0, 0 }}) : many int8unsigned, ranged)"
    (answers node_str
       (run ~types
          (N.merge ~left:run_ ~lo:(i 0) ~mid:(i 2) ~right:N.Zeros ~hi:(i 4))));
  let ints =
    produced ~types:[ ("#zs", Type.ListType) ] int32 (i 2) (lv "#zs")
  in
  check "an int array cut between its elements"
    "({{ l-nth(#zs, 0) }} : many int32, ranged), ({{ l-nth(#zs, 1) }} : many \
     int32, ranged)"
    (answers
       (function
         | Ok (l, r) -> node_str l ^ ", " ^ node_str r
         | Error _ -> "declines")
       (run
          ~types:[ ("#zs", Type.ListType) ]
          (N.split ints ~lo:(i 0) ~hi:(i 8) ~at:(i 4))))

(* produce over literals, and the export *)
let () =
  let branches xs =
    match
      run
        (N.produce Array ~lo:(i 0)
           ~ins:[ i 1; A.chunk_expr int8u ]
           ~outs:[ xs ])
    with
    | bs -> count bs
    | exception Failure _ -> "raises"
  in
  check "a char array produced holding 300: branches" "0"
    (branches (Expr.EList [ i 300 ]));
  check "a char array produced holding a fragment value: branches" "raises"
    (branches (Expr.EList [ Expr.EList [ Expr.Lit (Loc "$l_b"); i 24 ] ]));
  check "a char array produced holding 7: branches" "1"
    (branches (Expr.EList [ i 7 ]));
  let types = [ ("#xs", Type.ListType); ("#n", Type.IntType) ] in
  let pfs = [ i 0 < lv "#n" ] in
  let bytes = produced ~pfs ~types int8u (lv "#n") (lv "#xs") in
  check "a char array exported, then produced again"
    "(#xs : many int8unsigned, ranged)"
    (match N.assertions bytes ~lo:(i 0) ~hi:(lv "#n") with
    | [ (start, p, ins, outs) ] ->
        answers
          (fun (n, _) -> node_str n)
          (run ~pfs ~types (N.produce p ~lo:start ~ins ~outs))
    | _ -> "?")

(* facts about elements nobody reads: an element may be undefined, so a produce
   and a consume learn nothing of it; in the class {{ "int" }}, a produce at a
   literal count and a consume at a literal width learn each element's type and
   range *)
let () =
  let a = lv "#a" and b = lv "#b" in
  let types = [ ("#xs", Type.ListType); ("#n", Type.IntType) ] in
  let produced_learns ?(cls = []) count ch xs goal =
    all_entail
      (Delayed.map
         (N.produce Array ~lo:(i 0)
            ~ins:([ i count; A.chunk_expr ch ] @ cls)
            ~outs:[ Expr.EList xs ])
         (fun _ -> Ok ()))
      (fun () -> goal)
  in
  check "a char array {{ #a, #b }} produced: #b not known to be a byte" "false"
    (produced_learns 2 int8u [ a; b ] (typed_int b && A.in_range int8u b));
  check "... in the class {{ \"int\" }}: #b typed and in [0, 256)" "true"
    (produced_learns ~cls:int_class 2 int8u [ a; b ]
       (typed_int b && A.in_range int8u b));
  check "an int array {{ #a }} produced: #a not known in [-2^31, 2^31)" "false"
    (produced_learns 1 int32 [ a ] (A.in_range int32 a));
  check "... in the class {{ \"int\" }}: #a in [-2^31, 2^31)" "true"
    (produced_learns ~cls:int_class 1 int32 [ a ] (A.in_range int32 a));
  let first ?cls () =
    start
    >>> prod_array ?cls ~ofs:(i 0) ~count:(lv "#n") int8u (lv "#xs")
    >>> cons_array ?cls ~ofs:(i 0) ~count:(i 1) int8u
  in
  let first_is_byte ?cls () =
    all_entail
      ~pfs:[ i 1 < lv "#n" ]
      ~types
      (Delayed.map (first ?cls ()) (Result.map (fun (_, vs) -> List.hd vs)))
      (fun l ->
        let e = Expr.list_nth_e l (i 0) in
        typed_int e && A.in_range int8u e)
  in
  check
    "a char array of symbolic count, its first byte consumed: the byte not \
     known to be a byte"
    "false" (first_is_byte ());
  check "... in the class {{ \"int\" }}: the byte typed and in [0, 256)" "true"
    (first_is_byte ~cls:int_class ())

(* the export of a run of a pointer's bytes *)
let () =
  let ptr = N.Single { chunk = int64; value = SV.Sptr ("$l_b", lv "#po") } in
  check "the first three bytes of a pointer, exported"
    "an array of 3, \"int8unsigned\", {{ \"ptr\" }}: {{ {{ $l_b, (#po i* 8) \
     }}, {{ $l_b, ((#po i* 8) i+ 1) }}, {{ $l_b, ((#po i* 8) i+ 2) }} }}"
    (answers
       (function
         | Ok (l, _) -> (
             match N.assertions l ~lo:(i 0) ~hi:(i 3) with
             | [ (_, Array, ins, [ v ]) ] ->
                 Fmt.str "an array of %s: %s"
                   (String.concat ", " (List.map e_str ins))
                   (e_str v)
             | _ -> "?"
             | exception Failure _ -> "raises")
         | Error _ -> "declines")
       (run
          ~types:[ ("#po", Type.IntType) ]
          (N.split ptr ~lo:(i 0) ~hi:(i 8) ~at:(i 3))))

(* arrays of the class {{ "ptr" }}: the fragments of the pointer {{ #l, #o }} *)
let () =
  let l = lv "#l" and o = lv "#o" in
  let types =
    [
      ("#q", Type.ListType);
      ("#l", Type.ObjectType);
      ("#o", Type.IntType);
      ("#n", Type.IntType);
    ]
  in
  let frag k = Expr.EList [ l; (o * i 8) + i k ] in
  let frags ks = Expr.EList (List.map frag ks) in
  let whole = [ 0; 1; 2; 3; 4; 5; 6; 7 ] in
  let bytes ?(cls = ptr_class) ?count ks =
    let count = Option.value ~default:(i (List.length ks)) count in
    prod_array ~cls ~ofs:(i 0) ~count int8u (frags ks)
  in
  let or_raises f = try f () with Failure _ -> "raises" in
  let branches d = or_raises (fun () -> count (run ~types d)) in
  let answer d = or_raises (fun () -> reads (run ~types (last d))) in
  check "eight fragments produced and loaded as a pointer" "{{ #l, #o }}"
    (answer (start >>> bytes whole >>> load int64 (i 0)));
  check "two of them the other way round" "undefined"
    (answer (start >>> bytes [ 1; 0; 2; 3; 4; 5; 6; 7 ] >>> load int64 (i 0)));
  check "one of them loaded as a byte" "undefined"
    (answer (start >>> bytes whole >>> load int8u (i 0)));
  check "one of them written over, the rest loaded as a pointer" "undefined"
    (answer
       (start >>> bytes whole
       >>> store int8u (i 0) (int_v (i 0))
       >>> load int64 (i 0)));
  let of_stored k n cls =
    start
    >>> prod_array ~ofs:(i 0) ~count:(i 1) int64
          (Expr.EList [ Expr.EList [ Expr.ALoc "#loc_b"; o ] ])
    >>> cons_array ~cls ~ofs:(i k) ~count:(i n) int8u
  in
  check "three bytes of a stored pointer consumed as fragments: their values"
    "{{ {{ #loc_b, ((#o i* 8) i+ 4) }}, {{ #loc_b, ((#o i* 8) i+ 5) }}, {{ \
     #loc_b, ((#o i* 8) i+ 6) }} }}"
    (answer (of_stored 4 3 ptr_class));
  check "... with no class, or in the class {{ \"int\" }}" "fails, fails"
    (answer (of_stored 4 4 []) ^ ", " ^ answer (of_stored 4 4 int_class));
  check "integers consumed as fragments" "fails"
    (answer
       (start
       >>> prod_array ~ofs:(i 0) ~count:(i 2) int8u (Expr.EList [ i 1; i 2 ])
       >>> cons_array ~cls:ptr_class ~ofs:(i 0) ~count:(i 2) int8u));
  check "undefined bytes consumed as fragments" "fails"
    (answer
       (start
       >>> prod_array ~ofs:(i 0) ~count:(i 1) int8u
             (Expr.EList [ Expr.Lit Undefined ])
       >>> cons_array ~cls:ptr_class ~ofs:(i 0) ~count:(i 1) int8u));
  check "a count that is the list's length, another, and one that is not known"
    "1, 0, 1"
    (String.concat ", "
       [
         branches (start >>> bytes [ 0; 1 ]);
         branches (start >>> bytes ~count:(i 3) [ 0; 1 ]);
         branches (start >>> bytes ~count:(lv "#n") [ 0; 1 ]);
       ]);
  check "... the last count is the length" "true"
    (all_entail ~types
       (Delayed.map
          (start >>> bytes ~count:(lv "#n") [ 0; 1 ])
          (Result.map ignore))
       (fun () -> lv "#n" == i 2));
  let produced ?(pfs = []) ?(cls = []) ?(ch = int8u) xs =
    or_raises (fun () ->
        count
          (run ~pfs ~types
             (N.produce Array ~lo:(i 0)
                ~ins:([ i 2; A.chunk_expr ch ] @ cls)
                ~outs:[ xs ])))
  in
  check "fragments with no class, or in the class {{ \"int\" }}"
    "raises, raises"
    (produced (frags [ 0; 1 ]) ^ ", " ^ produced ~cls:int_class (frags [ 0; 1 ]));
  check "a fragment beside an integer, with no class and in {{ \"ptr\" }}"
    "raises, raises"
    (let mixed = Expr.EList [ frag 0; i 7 ] in
     produced mixed ^ ", " ^ produced ~cls:ptr_class mixed);
  check "a pointer in an array of int" "raises"
    (produced ~ch:int32 (Expr.EList [ Expr.EList [ l; o ]; i 7 ]));
  check "a list the path states equal to fragments, or an element of one"
    "raises, raises"
    (produced ~pfs:[ lv "#q" == frags [ 0; 1 ] ] (lv "#q")
    ^ ", "
    ^ produced ~pfs:[ lv "#e" == frag 0 ] (Expr.EList [ lv "#e"; i 7 ]));
  check "a list that a fact learned on the way states equal to fragments"
    "raises"
    (or_raises (fun () ->
         count
           (run ~types
              (let open Delayed.Syntax in
               let* () =
                 Delayed.return ~learned:[ lv "#q" == frags [ 0; 1 ] ] ()
               in
               N.produce Array ~lo:(i 0)
                 ~ins:[ i 2; A.chunk_expr int8u ]
                 ~outs:[ lv "#q" ]))));
  check "a list that is not known, in {{ \"ptr\" }}, and with no class"
    "raises, 1"
    (produced ~cls:ptr_class (lv "#q") ^ ", " ^ produced (lv "#q"));
  check "a class that is neither" "raises"
    (produced ~cls:[ Expr.EList [ str "float" ] ] (Expr.EList [ i 1; i 2 ]))

let () =
  Fmt.pr "@.%d checks, %d failures@." !checks !failures;
  if Stdlib.( > ) !failures 0 then exit 1
