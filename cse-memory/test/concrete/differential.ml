(* The differential sample: the action sequences of differential/sequences.txt
   run on the concrete memory (Cse_memory.Cse_concrete.ShapedMemory), each
   result printed in Rocq's syntax, and compared line by line with
   differential/expected.txt, the results Rocq computes for the same sequences
   on the shaped memory's step (bot_theories/ShapedMemory.v). Each line is
   every step's outcome and outputs, then the final entries of the first two
   blocks, trees whole. differential/gen.py makes both files and says how.

   usage: differential.exe SEQUENCES EXPECTED *)

open Cse_memory.Cse_concrete
open PointerMemory
module ST = ShapedTree
module SM = ShapedMemory
module CN = CompactNode
module AN = ArrayNode
module U = UndefinedSingle
module S = PtrSingle
module V = Val
open TreeNode

(* ------------------------------------------------------------------ *)
(* Reading a sequence                                                 *)
(* ------------------------------------------------------------------ *)

(* A block [b] of the sequences is the location [$l<b>], the key [b - 1]. *)
let loc b = "$l" ^ b

let value tok : V.t =
  match String.split_on_char ':' tok with
  | [ "ptr"; b; o ] -> VPtr (loc b, Z.of_string o)
  | [ "int"; z ] -> VInt (Z.of_string z)
  | [ "nat"; n ] -> VNat (Z.of_string n)
  | [ "bool"; b ] -> VBool (bool_of_string b)
  | [ "str"; s ] -> VString s
  | [ "undef" ] -> VUndef
  | [ "null" ] -> VNull
  | _ -> failwith ("differential: a value " ^ tok)

let action = function
  | "alloc" -> SM.alloc
  | "load" -> SM.load
  | "store" -> SM.store
  | "free" -> SM.free
  | "drop" -> SM.drop_perm
  | "valid" -> SM.valid_pointer
  | "move" -> SM.move
  | a -> failwith ("differential: an action " ^ a)

let sequence line =
  List.map
    (fun step ->
      match String.split_on_char ' ' (String.trim step) with
      | a :: vs -> (action a, List.map value vs)
      | [] -> failwith "differential: an empty step")
    (Str.split (Str.regexp_string " | ") line)

(* ------------------------------------------------------------------ *)
(* Printing in Rocq's syntax                                          *)
(* ------------------------------------------------------------------ *)

let zs z = if Z.sign z < 0 then "(" ^ Z.to_string z ^ ")" else Z.to_string z
let blk l = String.sub l 2 (String.length l - 2)
let key l = string_of_int (int_of_string (blk l) - 1)

let chunk (c : Cse_memory.Chunk.t) =
  match c with
  | Mint8signed -> "(true, 0)"
  | Mint8unsigned -> "(false, 0)"
  | Mint16signed -> "(true, 1)"
  | Mint16unsigned -> "(false, 1)"
  | Mint32 -> "(true, 2)"
  | Mint64 | Mptr -> "(true, 3)"
  | Mfloat32 | Mfloat64 | Mcap _ ->
      failwith "differential: a float or a capability chunk"

let svalue = function
  | S.Inner z -> "Inner " ^ zs z
  | S.Piece (b, o, n) -> Printf.sprintf "Piece %s %s %d" (blk b) (zs o) n

let uvalue = function
  | U.Inner x -> "VInner (" ^ svalue x ^ ")"
  | U.Undefined -> "VUndefined"
  | U.Float _ | Float_byte _ -> failwith "differential: a float value"

let an = function
  | AN.Single_node (v, c) ->
      Printf.sprintf "single_node (%s, %s)" (uvalue v) (chunk c)
  | AN.Array_node (vs, c) ->
      Printf.sprintf "array_node ([%s], %s)"
        (String.concat "; " (List.map uvalue vs))
        (chunk c)

let cn = function
  | CN.FromArray a -> "FromArray (" ^ an a ^ ")"
  | CN.Compact (U.UZeros, k) -> "Compact (UInner UZeros) " ^ zs k
  | CN.Compact (U.UUndef, k) -> "Compact UUndef " ^ zs k

let tn = function
  | Owned n -> "Owned (" ^ cn n ^ ")"
  | NotOwned NotOwnedTotally -> "NotOwned NotOwnedTotally"
  | NotOwned NotOwnedPartially -> "NotOwned NotOwnedPartially"

let rec tree = function
  | ST.Leaf (n, lo, hi) ->
      Printf.sprintf "Leaf (%s) %s %s" (tn n) (zs lo) (zs hi)
  | ST.Branch (n, lo, hi, l, r) ->
      Printf.sprintf "Branch (%s) %s %s (%s) (%s)"
        (tn (Lazy.force n))
        (zs lo) (zs hi) (tree l) (tree r)

let entry : SM.Free.t -> string = function
  | SL (op, (otr, ob)) ->
      Printf.sprintf "SL (%s, (%s, %s))"
        (match op with
        | Some n -> "Some " ^ string_of_int n
        | None -> "None")
        (match otr with
        | Some t -> "Some (" ^ tree t ^ ")"
        | None -> "None")
        (match ob with
        | Some b -> "Some " ^ zs b
        | None -> "None")
  | SR -> "SR (Some ())"
  | SZERO -> "SZERO"

let rec v : V.t -> string = function
  | VNull -> "VNull"
  | VUndef -> "VUndef"
  | VBool b -> "VBool " ^ string_of_bool b
  | VNat n -> "VNat " ^ zs n
  | VInt i -> "VInt " ^ zs i
  | VLoc l -> "VNat " ^ key l
  | VPtr (l, o) -> Printf.sprintf "VPtr %s %s" (blk l) (zs o)
  | VString s -> Printf.sprintf "VString \"%s\"" s
  | VList vs -> "VList [" ^ String.concat "; " (List.map v vs) ^ "]"
  | VSingle _ | VFloat _ | VCap _ ->
      failwith "differential: a float or a capability value"

let co : V.coutcome -> string = function
  | Cout_ok -> "cout_ok"
  | Cout_err -> "cout_err"
  | Cout_miss -> "cout_miss"

(* [run_all]: each step's result, then the entries at keys 0 and 1; a step
   the reference leaves undefined is [None], and ends the run *)
let run acts =
  let rec go mu acc = function
    | [] -> (List.rev acc, mu)
    | (a, vs) :: rest -> (
        match SM.step mu a vs with
        | c, mu', outs ->
            go mu'
              (Printf.sprintf "Some (%s, [%s])" (co c)
                 (String.concat "; " (List.map v outs))
              :: acc)
              rest
        | exception SM.Undefined_step _ -> (List.rev ("None" :: acc), mu))
  in
  let outs, mu = go SM.initial [] acts in
  Printf.sprintf "([%s], %s, %s)" (String.concat "; " outs)
    (entry (SM.Map.get_entry "$l1" mu))
    (entry (SM.Map.get_entry "$l2" mu))

(* gen.py's [canon]: spaces collapsed, none after an opening bracket or before
   a closing one, a semicolon or a comma *)
let canon s =
  let s = Str.global_replace (Str.regexp "[ \t\n]+") " " (String.trim s) in
  let s = Str.global_replace (Str.regexp "\\([([]\\) ") "\\1" s in
  Str.global_replace (Str.regexp " \\([])];,]\\)") "\\1" s

let lines file =
  let ic = open_in file in
  let rec go acc =
    match input_line ic with
    | l -> go (if String.trim l = "" then acc else l :: acc)
    | exception End_of_file ->
        close_in ic;
        List.rev acc
  in
  go []

let () =
  let seqs = lines Sys.argv.(1) and expected = lines Sys.argv.(2) in
  if List.length seqs <> List.length expected then (
    Fmt.pr "FAIL %d sequences, %d expected results@." (List.length seqs)
      (List.length expected);
    exit 1);
  let failures = ref 0 and steps = ref 0 in
  List.iteri
    (fun i (line, exp) ->
      let acts = sequence line in
      steps := !steps + List.length acts;
      let actual = canon (run acts) and exp = canon exp in
      if not (String.equal actual exp) then (
        incr failures;
        let n = min (String.length actual) (String.length exp) in
        let k =
          let rec first j =
            if j >= n || actual.[j] <> exp.[j] then j else first (j + 1)
          in
          first 0
        in
        let around s =
          String.sub s
            (max 0 (k - 80))
            (min (String.length s - max 0 (k - 80)) 200)
        in
        Fmt.pr
          "FAIL sequence %d, at character %d@.  rocq:  ...%s@.  ocaml: ...%s@."
          i k (around exp) (around actual)))
    (List.combine seqs expected);
  Fmt.pr "%d sequences, %d steps, %d differences from Rocq@." (List.length seqs)
    !steps !failures;
  if !failures > 0 then exit 1
