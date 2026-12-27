(* The differential sample of the capability stack: the calls of
   differential/sequences.txt run on the concrete half, each result compared
   with the one that the Rocq computes for the same calls
   (bot_theories/Stacks/Cheri/CheriMemory16.v, [step]), kept in
   differential/expected.txt. Its first line names the commit of the Rocq. A
   line holds the answer of every call, then the entries of the first three
   blocks, trees whole and as they are cut. cse-memory/test/concrete/
   differential/gen.py makes both files with its option --capabilities and says
   how; its preamble has the functions of this file that print a result, under
   the same names.

   The symbolic half runs the same calls. Its answers are compared with the
   concrete half's, those of a load of every byte at the end among them; the two
   trees may be cut in other places. Every sequence runs on the stack with the
   blocks' permission level, and one that lowers no level on the stack without
   it too. The program fails if those are less than a third of the sample.

   usage: differential.exe SEQUENCES EXPECTED *)

module Conc = Cheri_gil_lib.Cheri_concrete
module Actions = Cheri_gil_lib.Actions
open Cse_concrete.Val
open Conc.CheriMemory
module T = ShapedTree
module Stack = Conc.CheriStack.Stack
module Below = Conc.CheriStack.Below

(* {1 Reading the calls} *)

(* A block [b] of the sequences is the location [$l<b>], the key [b - 1]. *)
let loc b = "$l" ^ b
let number l = String.sub l 2 (String.length l - 2)
let z = Z.of_string

(* [lacks] names the tag, if it is off, and each permission that is missing. *)
let capability b ofs base length lacks : capability =
  let on x = not (String.contains lacks x) in
  {
    tag = on 't';
    ptr = (loc b, z ofs);
    base = z base;
    length = z length;
    load = on '0';
    cap_load = on '1';
    store = on '2';
    cap_store = on '3';
    cap_store_local = on '4';
    global = on '5';
  }

let argument token =
  match String.split_on_char ':' token with
  | [ "int"; i ] -> VInt (z i)
  | [ "str"; s ] -> VString s
  | [ "nat"; n ] -> VNat (z n)
  | [ "ptr"; b; o ] -> VPtr (loc b, z o)
  | [ "undef" ] -> VUndef
  | [ "cap"; b; o; base; n; lacks ] -> VCap (capability b o base n lacks)
  | [ "frag"; i; b; o; base; n; lacks ] ->
      VList [ VInt (z i); VCap (capability b o base n lacks) ]
  | _ -> Fmt.failwith "differential: the argument %s" token

let action : string -> Both.act = function
  | "alloc" -> Layer (Checked Checked_alloc)
  | "load" -> Layer (Checked Checked_load)
  | "store" -> Layer (Checked Checked_store)
  | "move" -> Layer (Checked Checked_move)
  | "store_zeros" -> Layer (Checked Checked_store_zeros)
  | "free" -> Layer Checked_free
  | "drop" -> Below Drop
  | a -> Fmt.failwith "differential: the action %s" a

let calls line =
  List.map
    (fun call ->
      match String.split_on_char ' ' (String.trim call) with
      | a :: args -> (action a, List.map argument args)
      | [] -> assert false)
    (String.split_on_char '|' line)

(* {1 Printing a result} *)

let listed ss = "[" ^ String.concat "; " ss ^ "]"
let text = Z.to_string

let cap (c : capability) =
  let off b s = if b then "" else s in
  Fmt.str "%s+%s[%s,%s]%s%s%s%s%s%s%s"
    (number (fst c.ptr))
    (text (snd c.ptr))
    (text c.base) (text c.length) (off c.tag "t") (off c.load "0")
    (off c.cap_load "1") (off c.store "2") (off c.cap_store "3")
    (off c.cap_store_local "4")
    (off c.global "5")

let rec value = function
  | VNull -> "null"
  | VUndef -> "undef"
  | VBool b -> string_of_bool b
  | VNat n -> "n" ^ text n
  | VInt i -> "i" ^ text i
  | VLoc l -> Fmt.str "n%d" (int_of_string (number l) - 1)
  | VPtr (l, o) -> Fmt.str "p%s+%s" (number l) (text o)
  | VString s -> s
  | VCap c -> "c" ^ cap c
  | VList vs -> listed (List.map value vs)
  | VSingle _ | VFloat _ -> "?"

let chunk ch =
  Fmt.str "%s%d"
    (match (ch : Chunk.t) with
    | Mint8unsigned | Mint16unsigned -> "u"
    | _ -> "s")
    (Cse_concrete.NodeConfig.chunk_size ch)

let uniform : UndefinedSingle.uniform -> string = function
  | UZeros -> "zeros"
  | UUndef -> "undef"

type item = Run of Z.t * Z.t * string | Other of string * int

let put s = function
  | Other (s', n) :: rest when String.equal s s' -> Other (s, n + 1) :: rest
  | rest -> Other (s, 1) :: rest

let items vs =
  let item (v : UndefinedSingle.value) rest =
    match v with
    | Inner (Piece x) -> (
        match (Conc.CapValue.fragment_of x, rest) with
        | Some (i, c), Run (j, k, c') :: rest'
          when Z.equal j (Z.succ i) && String.equal (cap c) c' ->
            Run (i, k, c') :: rest'
        | Some (i, c), _ -> Run (i, i, cap c) :: rest
        | None, _ -> put (value x) rest)
    | Inner (Inner x) -> put ("i" ^ text x) rest
    | Undefined -> put "undef" rest
    | Float _ | Float_byte _ -> put "?" rest
  in
  List.fold_right item vs []

let show_item = function
  | Run (i, j, c) -> Fmt.str "f%s-%s %s" (text i) (text j) c
  | Other (s, n) -> if n = 1 then s else Fmt.str "%s x%d" s n

let node : T.TN.tnode -> string = function
  | Owned (FromArray (Single_node (v, ch))) ->
      chunk ch ^ " " ^ String.concat "" (List.map show_item (items [ v ]))
  | Owned (FromArray (Array_node (vs, ch))) ->
      chunk ch ^ " " ^ listed (List.map show_item (items vs))
  | Owned (Compact (u, k)) -> uniform u ^ " " ^ text k
  | NotOwned NotOwnedTotally -> "none"
  | NotOwned NotOwnedPartially -> "part"

let rec tree = function
  | T.Leaf (n, lo, hi) -> Fmt.str "(%s-%s %s)" (text lo) (text hi) (node n)
  | T.Branch (n, lo, hi, l, r) ->
      Fmt.str "(%s-%s %s %s %s)" (text lo) (text hi)
        (node (Lazy.force n))
        (tree l) (tree r)

let entry : ShapedMemory.Free.t -> string = function
  | SL (level, (t, bound)) ->
      let held name show = Option.fold ~none:("no " ^ name) ~some:show in
      String.concat ", "
        [
          held "level" (Fmt.str "level %d") level;
          held "bound" (fun n -> "bound " ^ text n) bound;
          held "tree" tree t;
        ]
  | SR -> "freed"
  | SZERO -> "none"

let answer (co : coutcome) outs =
  (match co with
  | Cout_ok -> "ok "
  | Cout_err -> "err "
  | Cout_miss -> "miss ")
  ^ listed (List.map value outs)

let step mu (a : Both.act) args =
  match a with
  | Layer a -> Stack.step mu a args
  | Tagged a -> Stack.tagged mu a args
  | Below a -> Below.step mu a args

let run_all calls =
  let line mu acc =
    let entry b = entry (ShapedMemory.Map.get_entry (loc b) mu) in
    String.concat " | " (List.rev_append acc (List.map entry [ "1"; "2"; "3" ]))
  in
  let rec from mu acc = function
    | [] -> line mu acc
    | (a, args) :: rest -> (
        match step mu a args with
        | co, mu, outs -> from mu (answer co outs :: acc) rest
        | exception ShapedMemory.Undefined_step _ -> line mu ("undefined" :: acc)
        )
  in
  from Stack.initial [] calls

(* {1 The symbolic half} *)

module Symbolic (B : Both.BELOW) = struct
  module Halves = Both.Halves (B)

  let on_both name st (act, args) =
    match Halves.conc_step st act args with
    | exception ShapedMemory.Undefined_step _ -> st
    | _, answer -> Halves.run name st act args answer

  (* A load of each byte of the block [b], if it is there *)
  let bytes b (st : Halves.state) =
    match ShapedMemory.Map.get_entry (loc b) st.conc with
    | SL (_, (_, Some bound)) ->
        let whole = Conc.CheriAuthorise.new_cap b Z.zero bound in
        List.init (Z.to_int bound) (fun i ->
            let c = Conc.CapValue.set_addr (Z.of_int i) whole in
            ( Both.Layer (Checked Checked_load),
              [ VCap c; VString "int8unsigned" ] ))
    | _ -> []

  let run name calls =
    let calls =
      List.map
        (fun (a, args) -> (a, List.map (Both.on_blocks number) args))
        calls
    in
    let all what st = List.fold_left (on_both (name ^ what)) st in
    let st = all ", a call" Halves.empty calls in
    ignore
      (List.fold_left
         (fun st b -> all (", a byte of " ^ b) st (bytes b st))
         st [ "1"; "2"; "3" ])
end

module With_level = Symbolic (Both.With_level)
module No_level = Symbolic (Both.No_level)

let lowers_level = List.exists (fun (a, _) -> a = Both.Below Drop)

(* {1 The comparison} *)

let lines file =
  In_channel.with_open_text file In_channel.input_all
  |> String.split_on_char '\n'
  |> List.filter (fun l -> l <> "" && l.[0] <> '#')

let () =
  let sequences = lines Sys.argv.(1) and expected = lines Sys.argv.(2) in
  if List.length sequences <> List.length expected then (
    Fmt.pr "FAIL %d sequences, %d expected results@." (List.length sequences)
      (List.length expected);
    exit 1);
  let steps = ref 0 and failures = ref 0 and without = ref 0 in
  List.iteri
    (fun i (sequence, expected) ->
      let calls = calls sequence in
      steps := !steps + List.length calls;
      let actual = run_all calls in
      if not (String.equal actual expected) then (
        incr failures;
        Fmt.pr "FAIL sequence %d@.  %s@.  rocq:  %s@.  ocaml: %s@." (i + 1)
          sequence expected actual);
      let name = Fmt.str "sequence %d" (i + 1) in
      With_level.run (name ^ ", with the level") calls;
      if not (lowers_level calls) then (
        incr without;
        No_level.run (name ^ ", without the level") calls))
    (List.combine sequences expected);
  Fmt.pr "%d sequences, %d steps, %d differences from Rocq@."
    (List.length sequences) !steps !failures;
  Fmt.pr "%d of them run without the level too@." !without;
  Both.check "a third of the sample runs without the level"
    (3 * !without >= List.length sequences);
  Both.finish "both halves";
  if !failures > 0 then exit 1
