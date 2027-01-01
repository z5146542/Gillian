(** Gillian-C's choices for the block ([Sigs.BLOCK_CHOICES]). Line numbers are
    those of [Gillian-C/lib/SHeapTree.ml] unless a file is named. *)

open Gil_syntax
open Monadic
open Cse_memory.Cse_states
module SS = Gillian.Utils.Containers.SS
module Fix = Gillian.Combinators.Fix
module Chunk = Cgil_lib.Chunk
module ValueTranslation = Cgil_lib.ValueTranslation

type node = GC_Node.t

(** {1 The bound} *)

(** [\[low, high)] (1114): a block that the runtime allocates starts at -8,
    below its header. *)
type extent = Expr.t * Expr.t [@@deriving yojson]

let pp_extent fmt (low, high) =
  Fmt.pf fmt "@[<h>[%a; %a[@]" Expr.pp low Expr.pp high

let extent_of_size size = (Expr.zero_i, size)
let upper = snd

(* 91-93, 1166-1169 *)
let within (low, high) ~lo ~hi = Expr.Infix.(low <= lo && hi <= high)

(* [Gillian-C/lib/MonadicSMemory.ml] 622-638 *)
let extent_of_args = function
  | [ Expr.EList [ low; high ] ] -> Some (Delayed.return (Some (low, high)))
  | [ Expr.Lit (LList [ low; high ]) ] ->
      Some (Delayed.return (Some (Expr.Lit low, Expr.Lit high)))
  | [ Expr.Lit Null ] -> Some (Delayed.return None)
  | _ -> None

(* [Gillian-C/lib/MonadicSMemory.ml] 610-620 *)
let extent_out (low, high) = Expr.EList [ low; high ]
let absent_extent_out = Some (Expr.Lit Null)

(* 1220-1222 *)
let instantiate = function
  | [ low; high ] -> Some ((low, high), (low, high))
  | _ -> None

let extent_lvars (low, high) = SS.union (Expr.lvars low) (Expr.lvars high)
let extent_alocs (low, high) = SS.union (Expr.alocs low) (Expr.alocs high)

let extent_is_concrete (low, high) =
  Expr.is_concrete low && Expr.is_concrete high

let extent_substitution ~le_subst (low, high) = (le_subst low, le_subst high)

(** {1 The resources} *)

(* A cell, a bound or [freed] produced over a held one replaces it (859-912,
   1208-1211; [Gillian-C/lib/MonadicSMemory.ml] 211-213). *)
let exclusive = false

(* The tree keeps its span when nothing of it is owned (635). *)
let keep_unowned_tree = true

(* An empty window is emp, decided above the memory ([MonadicSMemory]). *)
let windows_not_empty = true

(* 1260-1275, 1293-1311, 1328-1365 *)
let consume_as_access = true

let n_ins (p : Sigs.node_pred) ~given:_ =
  match p with
  | Single | Hole | Zeros -> 1
  | Array -> 2
  | Part -> failwith "GC_Choices: Gillian-C has no resource for part of a value"

let describes = GC_Node.describes

let permissions =
  Some
    {
      Sigs.exact = GC_Node.exact_perm;
      writable = GC_Node.at_least Writable;
      inherit_from = GC_Node.with_perm_of;
      freeable = GC_Node.at_least Freeable;
      (* 1189-1194 *)
      outside = (fun (low, high) ofs -> Expr.Infix.(ofs < low || ofs > high));
      (* 1247 *)
      whole = (fun (low, high) ~lo ~hi -> Expr.Infix.(lo == low && hi == high));
      drop = GC_Node.with_perm;
      rejoin = GC_Node.with_perms_of_children;
    }

(** {1 The fixes of bi-abduction}

    Lines are those of [Gillian-C/lib/MonadicSMemory.ml]; the failures that
    [SHeapTree] calls [Fixable] are at its lines 355, 925, 951, 1270, 1302, 1422
    and 1440. *)

(* A store on a block that holds no tree is fixed as a load is
   ([SHeapTree.ml] 1440). A window held in part, an array's window in a tree, and
   a hole's or zeros' have no fix. *)
let fixed_as (use : Sigs.use) (held : Sigs.held) =
  match (use, held) with
  | Writing, (No_block | None_of_it) -> Some `Store
  | Writing, No_tree
  | (Reading | Taking Single), (No_block | No_tree | None_of_it)
  | Taking Array, (No_block | No_tree) -> Some `Load
  | _ -> None

(* 865-954. A 64-bit integer chunk is given an integer, never a pointer; no range
   is stated; a store is offered undefined bytes first. *)
let access_fixes access ~ofs chunk =
  let open Cgil_lib.CConstants.VTypes in
  let chunk = GC_Node.of_port chunk in
  let freeable = Expr.string (ValueTranslation.string_of_permission Freeable) in
  let single value =
    Fix.core_pred Sigs.Single
      [ ofs; Expr.string (ValueTranslation.string_of_chunk chunk) ]
      [ value; freeable ]
  in
  let fresh () = Expr.LVar (LVar.alloc ()) in
  let number kind gil_type =
    let x = fresh () in
    [ [ single (EList [ Expr.string kind; x ]); Fix.types [ (x, gil_type) ] ] ]
  in
  let cells =
    match chunk with
    | Mptr ->
        let loc = fresh () in
        let o = fresh () in
        let null = if Compcert.Archi.ptr64 then long_type else int_type in
        [
          [
            single (EList [ loc; o ]);
            Fix.types [ (loc, Type.ObjectType); (o, Type.IntType) ];
          ];
          [ single (EList [ Expr.string null; Expr.int 0 ]) ];
        ]
    | Mfloat32 -> number single_type NumberType
    | Mfloat64 -> number float_type NumberType
    | Mint64 -> number long_type IntType
    | _ -> number int_type IntType
  in
  match access with
  | `Load -> cells
  | `Store ->
      let hi = Expr.Infix.(ofs + Expr.int (Chunk.size chunk)) in
      [ Fix.core_pred Sigs.Hole [ ofs; hi ] [ freeable ] ] :: cells

(* Neither a window without a chunk nor a bound is given a fix (955-985). *)
let window_fixes ~lo:_ ~hi:_ = []
let extent_fixes () = []
