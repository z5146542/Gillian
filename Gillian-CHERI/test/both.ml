(* One run of the capability layers on both halves, the concrete and the
   symbolic, from the same arguments. A block is written "1", "2", ... in the
   order of allocation, whatever each half names it. *)

open Gil_syntax
open Monadic
open Cse_concrete.Val
module Conc = Cheri_gil_lib.Cheri_concrete
module Symb = Cheri_gil_lib.Cheri_states
module Actions = Cheri_gil_lib.Actions
module Conc_stack = Conc.CheriStack.Stack
module Conc_below = Conc.CheriStack.Below
module Symb_stack = Symb.CheriStack.Make (Symb.CheriMemory.Memory)

let passes = ref 0
let failures = ref 0

let check name b =
  if b then incr passes
  else (
    incr failures;
    Fmt.pr "FAIL %s@." name)

let finish program =
  Fmt.pr "%s: %d checks passed, %d failed@." program !passes !failures;
  if !failures > 0 then exit 1

(* An action of the layers, of the tags without the checks, or of the memory
   below both *)
type act =
  | Layer of Actions.freeing_action
  | Tagged of Actions.block_action
  | Below of Actions.block_action

type answer =
  | Answers of t list
  | Refused of string (* by a check: the name alone *)
  | Failed_below of t list
    (* the concrete outputs; of the symbolic error only a permission's name is
         read *)
  | Missed
[@@deriving eq]

let pp_answer fmt = function
  | Answers vs -> Fmt.pf fmt "ok %a" (Fmt.Dump.list pp) vs
  | Refused err -> Fmt.pf fmt "refused %s" err
  | Failed_below vs -> Fmt.pf fmt "below %a" (Fmt.Dump.list pp) vs
  | Missed -> Fmt.string fmt "miss"

type state = {
  conc : Conc_stack.t;
  symb : Symb_stack.t;
  pc : Pc.t;
  locs : Expr.t list;
}

let pc_of facts =
  Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma:(Engine.Type_env.init ())
    ~matching:false ()

let empty =
  {
    conc = Conc_stack.initial;
    symb = Symb_stack.empty ();
    pc = pc_of [];
    locs = [];
  }

(* {1 The concrete half} *)

let rec on_blocks f = function
  | VPtr (b, o) -> VPtr (f b, o)
  | VCap c -> VCap { c with ptr = (f (fst c.ptr), snd c.ptr) }
  | VLoc b -> VLoc (f b)
  | VList vs -> VList (List.map (on_blocks f) vs)
  | v -> v

let key b = "$l" ^ b
let number k = String.sub k 2 (String.length k - 2)

let conc_run st act vs =
  let vs = List.map (on_blocks key) vs in
  let co, mu, outs =
    match act with
    | Layer a -> Conc_stack.step st.conc a vs
    | Tagged a -> Conc_stack.tagged st.conc a vs
    | Below a -> Conc_below.step st.conc a vs
  in
  (co, mu, List.map (on_blocks number) outs)

(* the outcome and what it says, a miss's too *)
let conc_outs st act vs =
  let co, _, outs = conc_run st act vs in
  (co, outs)

let conc_step st act vs =
  let co, mu, outs = conc_run st act vs in
  let answer =
    match (co, outs) with
    | Cout_ok, outs -> Answers outs
    | Cout_err, [ VString err ] -> Refused err
    | Cout_err, outs -> Failed_below outs
    | Cout_miss, _ -> Missed
  in
  (mu, answer)

(* {1 The symbolic half} *)

let cap_expr loc (c : capability) =
  let b = Expr.bool in
  Expr.EList
    [
      b c.tag;
      EList [ loc (fst c.ptr); Expr.int_z (snd c.ptr) ];
      Expr.int_z c.base;
      Expr.int_z c.length;
      b c.load;
      b c.cap_load;
      b c.store;
      b c.cap_store;
      b c.cap_store_local;
      b c.global;
    ]

let rec expr_of loc : t -> Expr.t = function
  | VInt i -> EList [ Expr.string "int"; Expr.int_z i ]
  | VNull | VUndef -> Lit Undefined
  | VBool b -> Expr.bool b
  | VString s -> Expr.string s
  | VPtr (b, o) -> EList [ loc b; Expr.int_z o ]
  | VCap c -> cap_expr loc c
  | VList [ VInt i; v ] -> EList [ Expr.int_z i; expr_of loc v ]
  | v -> Fmt.failwith "Both.expr_of: %a" pp v

(* A size is a bare integer, and a stored one has its type beside it. *)
let args_expr loc act vs =
  let size = function
    | VInt n -> Expr.int_z n
    | v -> expr_of loc v
  in
  match (act, vs) with
  | (Layer (Checked Checked_alloc) | Below Alloc), [ n ] -> [ size n ]
  | (Layer (Checked Checked_move) | Below (Move _)), [ d; s; n ] ->
      [ expr_of loc d; expr_of loc s; size n ]
  | _ -> List.map (expr_of loc) vs

let loc_in locs b =
  match List.nth_opt locs (int_of_string b - 1) with
  | Some l -> l
  | None -> Expr.Lit (Loc ("$l_unknown" ^ b))

let symb_run st act args =
  let d =
    match act with
    | Layer a -> Symb_stack.step a st.symb args
    | Tagged a ->
        Symb.CheriActions.lift_below (Symb_stack.Tagged.run a st.symb args)
    | Below a ->
        Symb.CheriActions.lift_below (Symb_stack.Below.run a st.symb args)
  in
  Delayed.resolve ~curr_pc:st.pc d

let reduced pc e =
  match Delayed.resolve ~curr_pc:pc (Delayed.reduce e) with
  | [ b ] -> Branch.value b
  | _ -> e

(* The permission that a move of the memory below is refused for, by each half *)
let violation_in text =
  match Str.(search_forward (regexp "Permit[A-Za-z]*Violation") text 0) with
  | _ -> Some (Str.matched_string text)
  | exception Not_found -> None

let violation_of outs =
  List.find_map
    (function
      | VString s -> violation_in s
      | _ -> None)
    outs

(* The one path's answer agrees with the concrete one. The arguments are the
   expressions [args], if given. *)
let symb_step ?args st act vs expected =
  let args =
    match args with
    | Some args -> args
    | None -> args_expr (loc_in st.locs) act vs
  in
  match symb_run st act args with
  | [ b ] -> (
      let pc = Branch.pc b in
      match (Branch.value b, expected) with
      | Ok (symb, outs), Answers vs ->
          let locs =
            match (act, outs) with
            | Layer (Checked Checked_alloc), [ c ] ->
                st.locs @ [ Symb.CapValue.block c ]
            | _ -> st.locs
          in
          let same =
            match (act, outs, vs) with
            | Below Alloc, _, _ -> true
            | _, [ EList [ Lit (String _); n ] ], [ VInt i ] ->
                Expr.equal (reduced pc n) (Expr.int_z i)
            | _, outs, vs ->
                List.equal Expr.equal
                  (List.map (reduced pc) outs)
                  (List.map (fun v -> reduced pc (expr_of (loc_in locs) v)) vs)
          in
          if same then Ok { st with symb; pc; locs }
          else Error (Fmt.str "answers %a" (Fmt.Dump.list Expr.pp) outs)
      | Error (Refused err), Refused err' when String.equal err err' -> Ok st
      | Error e, Missed when Symb_stack.can_fix e -> Ok st
      | Error (Below _ as e), Failed_below outs
        when (not (Symb_stack.can_fix e))
             && violation_in (Symb_stack.show_err_t e) = violation_of outs ->
          Ok st
      | Ok (_, outs), _ ->
          Error (Fmt.str "answers %a" (Fmt.Dump.list Expr.pp) outs)
      | Error e, _ -> Error (Symb_stack.show_err_t e))
  | bs -> Error (Fmt.str "%d paths" (List.length bs))

(* {1 A run} *)

(* The integer [n] of type [nat], and [null] beside undefined, are one with the
   other in GIL: a run with either is the concrete half's alone. *)
let rec concrete_only = function
  | VNat _ -> true
  | VList vs -> List.exists concrete_only vs
  | _ -> false

(* The state after [act], when it answers [expected] on both halves *)
let run ?args name st act vs expected =
  let conc, answer = conc_step st act vs in
  if not (equal_answer answer expected) then
    Fmt.pr "     concrete: %a, not %a@." pp_answer answer pp_answer expected;
  check (name ^ ", concrete") (equal_answer answer expected);
  if List.exists concrete_only vs then { st with conc }
  else
    match symb_step ?args { st with conc } act vs expected with
    | Ok st ->
        check (name ^ ", symbolic") true;
        st
    | Error got ->
        Fmt.pr "     symbolic: %s, not %a@." got pp_answer expected;
        check (name ^ ", symbolic") false;
        { st with conc }

(* The calls of [script], each from the state that the one before it left. An
   error leaves the state as it was. *)
let play name st script =
  let _, st =
    List.fold_left
      (fun (i, st) (act, vs, expected) ->
        (i + 1, run (Fmt.str "%s %d" name i) st act vs expected))
      (1, st) script
  in
  st

(* {1 A part of a block}

   No action makes one. The concrete half builds the tree; the symbolic tree is
   abstract ([Sigs.STACK_BLOCK]), and its state is produced from the block's
   resources, as a specification's is. *)

(* The block "1" of 32 bytes, with only the bytes 0 to 15. The concrete memory
   has a level for each block, and the symbolic one has none. *)
let half =
  let module T = Conc.CheriMemory.ShapedTree in
  let module SM = Conc.CheriMemory.ShapedMemory in
  let sixteen = Z.of_int 16 and bound = Z.of_int 32 in
  let leaf = T.Leaf (T.TN.Owned (T.CN.init_content sixteen), Z.zero, sixteen) in
  let level = Some SM.Perm.lvl_freeable in
  let conc =
    SM.Map.insert (key "1")
      (SM.Free.SL (level, (Some leaf, Some bound)))
      empty.conc
  in
  let loc = Expr.Lit (Loc (key "1")) in
  let produce (symb, pc) (name, args) =
    let p = Option.get (Symb_stack.pred_from_str name) in
    match
      Delayed.resolve ~curr_pc:pc (Symb_stack.produce p symb (loc :: args))
    with
    | [ b ] -> (Branch.value b, Branch.pc b)
    | bs -> Fmt.failwith "half: %s has %d paths" name (List.length bs)
  in
  let symb, pc =
    List.fold_left produce (empty.symb, empty.pc)
      [
        ("bounds", [ Expr.int_z bound ]);
        ("hole", [ Expr.zero_i; Expr.int_z sixteen ]);
      ]
  in
  { conc; symb; pc; locs = [ loc ] }

(* {1 A symbolic run, with an unknown in the arguments} *)

(* What a path ends with *)
let ending = function
  | Ok _ -> "ok"
  | Error (Symb.CheriActions.Refused err) -> err
  | Error (Abort _) -> "abort"
  | Error (Below _ as e) ->
      Option.value (violation_in (Symb_stack.show_err_t e)) ~default:"below"

(* Each path of [act] ends as one of [cases] says, and knows that case's fact;
   and each case has a path. *)
let paths ?(facts = []) name st ~types act args cases =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, ty) -> Engine.Type_env.update gamma x ty) types;
  let pc = Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false () in
  let bs = symb_run { st with pc } act args in
  let ends = List.map (fun b -> ending (Branch.value b)) bs in
  let name = Fmt.str "%s: %a" name Fmt.(list ~sep:comma string) ends in
  check (name ^ ", the endings")
    (List.sort_uniq compare ends = List.sort compare (List.map fst cases));
  List.iter
    (fun b ->
      let fact = List.assoc_opt (ending (Branch.value b)) cases in
      check
        (Fmt.str "%s, %s" name (ending (Branch.value b)))
        (match fact with
        | None -> false
        | Some fact -> FOSolver.check_entailment ~pc:(Branch.pc b) fact))
    bs

let expect ?args name st act vs expected =
  ignore (run ?args name st act vs expected : state)
