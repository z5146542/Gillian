(** One block of the CSE block-tree stack: a tree over a node layer, and a
    bound.

    The tree is Gillian-C's [SHeapTree] tree ([Gillian-C/lib/SHeapTree.ml],
    cited below as [SHeapTree.ml:n]) over CSE's nodes, as the Rocq development
    states it in [bot_theories/ShapedTree.v]: the same descent with both
    rotations and their re-entries, [extract], [add_to_the_left] and
    [add_to_the_right], the leaf split, [extend_if_needed], [realign] keeping
    its nodes, [of_children_s] folding by the fold test and [with_children]
    never folding. Which comparisons branch, what a step publishes and where it
    aborts follow the symbolic tree ([bot_theories/BlockTree.v], [sframe] and
    [sbt_eval]); the resources, produce and consume follow the canonical block
    ([bot_theories/CanonicalTree.v]).

    The tree ([Make_tree]) and the block around it ([Make_block]) are two
    functors. What the block decides beside its nodes is an argument
    ([Sigs.BLOCK_CHOICES]). [Make] and [Make_unsealed] pass CSE's
    ([Cse_choices]), and the rest of this comment, and the comments on the
    block, describe the block with those unless they name the argument [C].

    The block is [\[0, bound)]: the bound is one size, and a block without a
    bound has no upper limit on its accesses. The tree's node is
    [NotOwned of qty | Owned of N.t] ([TreeNode.v] [tnode]), with no permission:
    permissions are per block, in the layer above.

    Invariant (the [wf] of [ShapedTree.v]): children are contiguous; a leaf is
    the unit or owned content; a branch's node agrees with the addresses under
    it -- owned exactly when all of them hold a cell, the unit exactly when none
    does, and decoding as their cells -- without having to be its children's
    merge; the tree ends at or below a held bound; and a tree that owns nothing
    is no tree. *)

open Gil_syntax
open Monadic
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module Subst = Gillian.Symbolic.Subst
module Recovery_tactic = Gillian.General.Recovery_tactic
module Fix = Gillian.Combinators.Fix

(** The tree over a node layer, without a bound. *)
module Make_tree (N : Sigs.NODE) = struct
  open Delayed.Syntax

  let ( let** ) = DR.bind
  let ( let++ ) = DR.map

  (** {1 The tree's node} *)

  type qty = Totally | Partially [@@deriving yojson, show]

  (** [TreeNode.v] [tnode]: Gillian-C's [Node.t] (SHeapTree.ml:136) without
      permissions. Ownership is the constructor. *)
  type tnode = NotOwned of qty | Owned of N.t [@@deriving yojson]

  let pp_tnode fmt = function
    | NotOwned Totally -> Fmt.string fmt "NotOwned Totally"
    | NotOwned Partially -> Fmt.string fmt "NotOwned Partially"
    | Owned n -> N.pp fmt n

  let towned = function
    | Owned _ -> true
    | NotOwned _ -> false

  let is_unit = function
    | NotOwned Totally -> true
    | _ -> false

  (** [NodeFold.v] at the CompCert configuration ([Compact_Fold]): Gillian-C's
      guard of [of_children_s] (SHeapTree.ml:617-622) on the merged node, with
      no permission clause. *)
  let tfolds = function
    | NotOwned Totally -> true
    | NotOwned Partially -> false
    | Owned n -> N.folds n

  (** {1 Ranges}

      (SHeapTree.ml:89-103) *)

  type range = Expr.t * Expr.t [@@deriving yojson]

  module Range = struct
    let pp fmt (a, b) = Fmt.pf fmt "@[<h>[%a; %a[@]" Expr.pp a Expr.pp b

    let is_equal (la, ha) (lb, hb) =
      let open Expr.Infix in
      la == lb && ha == hb

    let is_inside (la, ha) (lb, hb) =
      let open Expr.Infix in
      lb <= la && ha <= hb

    let point_strictly_inside x (l, h) =
      let open Expr.Infix in
      l < x && x < h

    let lvars (a, b) = SS.union (Expr.lvars a) (Expr.lvars b)
    let alocs (a, b) = SS.union (Expr.alocs a) (Expr.alocs b)
    let is_concrete (a, b) = Expr.is_concrete a && Expr.is_concrete b
  end

  (** {1 The tree} *)

  type tree = { node : tnode; span : range; children : (tree * tree) option }
  [@@deriving yojson]

  let leaf node span = { node; span; children = None }
  let unit_leaf span = leaf (NotOwned Totally) span

  let rec pp_tree fmt t =
    match t.children with
    | None -> Fmt.pf fmt "@[<h>%a %a@]" Range.pp t.span pp_tnode t.node
    | Some (l, r) ->
        Fmt.pf fmt "@[<v 2>%a %a@,%a@,%a@]" Range.pp t.span pp_tnode t.node
          pp_tree l pp_tree r

  (** [TreeNode.v] [tmerge], Gillian-C's [Node.merge] (SHeapTree.ml:251): the
      tree's two [NotOwned] rows, and owned content merged by the node layer
      with the three positions [lo], [mid], [hi]. *)
  let tmerge (l : tree) (r : tree) : tnode Delayed.t =
    let lo, mid = l.span in
    let _, hi = r.span in
    match (l.node, r.node) with
    | NotOwned Totally, NotOwned Totally -> Delayed.return (NotOwned Totally)
    | NotOwned _, _ | _, NotOwned _ -> Delayed.return (NotOwned Partially)
    | Owned a, Owned b ->
        let+ n = N.merge ~left:a ~lo ~mid ~right:b ~hi in
        Owned n

  (** [TreeNode.v] [tsplit], Gillian-C's [Node.split] (SHeapTree.ml:217): the
      unit splits into two units without asking the node layer; a partially
      owned node is never split (a leaf never holds one); owned content splits
      as the node layer says, which may decline. *)
  let tsplit node ~lo ~hi ~at : (tnode * tnode, Sigs.decline) DR.t =
    match node with
    | NotOwned Totally -> DR.ok (NotOwned Totally, NotOwned Totally)
    | NotOwned Partially -> DR.error "split: a partially owned node"
    | Owned a ->
        let++ a1, a2 = N.split a ~lo ~hi ~at in
        (Owned a1, Owned a2)

  (** [with_children] (SHeapTree.ml:606; [ShapedTree.v] [with_children]): the
      node and the span kept, the children replaced. Never folds. *)
  let with_children t ~left ~right = { t with children = Some (left, right) }

  (** [of_children_s] (SHeapTree.ml:609-624; [ShapedTree.v] [of_children_s]):
      the children's merge, and a leaf holding it when it folds. *)
  let of_children_s ~left ~right : tree Delayed.t =
    let+ node = tmerge left right in
    let span = (fst left.span, snd right.span) in
    if tfolds node then leaf node span
    else { node; span; children = Some (left, right) }

  (** A parent over two children holding their merge, never folded: the rebuild
      of [BlockTree.v] [ssplit_suffix], which has no [of_children_s] behind it.
  *)
  let branch_no_fold ~left ~right : tree Delayed.t =
    let+ node = tmerge left right in
    {
      node;
      span = (fst left.span, snd right.span);
      children = Some (left, right);
    }

  (** [ShapedTree.v] [rp_mode]: [Keep] is [with_children] with the found window
      left in place (Gillian-C's load, SHeapTree.ml:938); [Merge rn] is
      [of_children] with the window replaced by [rn window]. [Rejoin] replaces
      the window and keeps what each parent's node says, for a change that the
      nodes carry beside their content: [parent] is given the parent's node and
      its two children's (Gillian-C's [update_parent_perm], SHeapTree.ml:628).
  *)
  type rebuild =
    | Keep
    | Merge of (tree -> tree)
    | Rejoin of {
        window : tree -> tree;
        parent : N.t -> left:N.t -> right:N.t -> N.t;
      }

  let rebuild rp t ~left ~right =
    match rp with
    | Keep -> Delayed.return (with_children t ~left ~right)
    | Merge _ -> of_children_s ~left ~right
    | Rejoin { parent; _ } ->
        let node =
          match (t.node, left.node, right.node) with
          | Owned n, Owned l, Owned r -> Owned (parent n ~left:l ~right:r)
          | n, _, _ -> n
        in
        Delayed.return (with_children { t with node } ~left ~right)

  let replace rp w =
    match rp with
    | Keep -> w
    | Merge rn -> rn w
    | Rejoin { window; _ } -> window w

  (** [split ~range] on a leaf the window lies strictly inside
      (SHeapTree.ml:653-692; [ShapedTree.v] [split]): one cut when the window
      shares an end with the leaf, two otherwise, the second piece kept above
      its own two halves. *)
  let split (lo, hi) (t : tree) : (tree * tree, Sigs.decline) DR.t =
    let ol, oh = t.span in
    if%sat Expr.Infix.(ol == lo) then
      let++ n1, n2 = tsplit t.node ~lo:ol ~hi:oh ~at:hi in
      (leaf n1 (ol, hi), leaf n2 (hi, oh))
    else
      if%sat Expr.Infix.(oh == hi) then
        let++ n1, n2 = tsplit t.node ~lo:ol ~hi:oh ~at:lo in
        (leaf n1 (ol, lo), leaf n2 (lo, oh))
      else
        let** n1, n2 = tsplit t.node ~lo:ol ~hi:oh ~at:lo in
        let full_right = leaf n2 (lo, oh) in
        let++ n21, n22 = tsplit n2 ~lo ~hi:oh ~at:hi in
        ( leaf n1 (ol, lo),
          with_children full_right
            ~left:(leaf n21 (lo, hi))
            ~right:(leaf n22 (hi, oh)) )

  (** [extend_if_needed] (SHeapTree.ml:694-716; [ShapedTree.v]
      [extend_if_needed]): unowned padding on whichever side the window leaves
      the tree, under a parent that never folds. The parent holds the tree's
      merge of its two children: [NotOwned Partially] when the tree owns
      something, [NotOwned Totally] when it owns nothing. *)
  let extend_if_needed (t : tree) (rl, rh) : tree Delayed.t =
    let sl, sh = t.span in
    let* t_with_left =
      if%sat Expr.Infix.(rl < sl) then
        let new_left = unit_leaf (rl, sl) in
        let+ node = tmerge new_left t in
        { node; span = (rl, sh); children = Some (new_left, t) }
      else Delayed.return t
    in
    let sl, sh = t_with_left.span in
    if%sat Expr.Infix.(sh < rh) then
      let new_right = unit_leaf (sh, rh) in
      let+ node = tmerge t_with_left new_right in
      { node; span = (sl, rh); children = Some (t_with_left, new_right) }
    else Delayed.return t_with_left

  (** [extract] (SHeapTree.ml:722-747; [ShapedTree.v] [extract]): the subtree at
      [range] and what is left without it, each parent on the way rebuilt by
      [of_children_s]. Reached only on a window just framed, so the leaf case
      does not occur. *)
  let rec extract (t : tree) range : (tree * tree option, Sigs.decline) DR.t =
    if%sat Range.is_equal range t.span then DR.ok (t, None)
    else
      match t.children with
      | None -> DR.error "extract: no subtree spans the window"
      | Some (left, right) ->
          if%sat Range.is_inside range left.span then
            let** extracted, new_left = extract left range in
            let* new_self =
              match new_left with
              | Some left -> of_children_s ~left ~right
              | None -> Delayed.return right
            in
            DR.ok (extracted, Some new_self)
          else
            let** extracted, new_right = extract right range in
            let* new_self =
              match new_right with
              | Some right -> of_children_s ~left ~right
              | None -> Delayed.return left
            in
            DR.ok (extracted, Some new_self)

  (** [add_to_the_right] (SHeapTree.ml:752-757). *)
  let rec add_to_the_right (t : tree) addition : tree Delayed.t =
    match t.children with
    | None -> of_children_s ~left:t ~right:addition
    | Some (left, right) ->
        let* right = add_to_the_right right addition in
        of_children_s ~left ~right

  (** [add_to_the_left] (SHeapTree.ml:759-764). *)
  let rec add_to_the_left (t : tree) addition : tree Delayed.t =
    match t.children with
    | None -> of_children_s ~left:addition ~right:t
    | Some (left, right) ->
        let* left = add_to_the_left left addition in
        of_children_s ~left ~right

  (** The descent: [frame_inside] (SHeapTree.ml:766-846; [ShapedTree.v]
      [frame_inside]; symbolically [BlockTree.v] [sframe]). Answers the framed
      window as it sits in the tree, and the tree after. Each test is an
      [if%sat], so a branch publishes its comparison or its negation and nothing
      else (no contiguity, no well-formedness: the OX publication).

      - the window is the span: replaced;
      - a branch whose midpoint is strictly inside the window: when the upper
        part is the right child's span the lower part is framed in the left
        child with nodes kept, extracted and added to the left of the right
        child; otherwise the upper part is framed in the right child, extracted
        and added to the right of the left child; the parent is rebuilt over the
        two by [of_children_s] and the descent re-enters it;
      - the window inside one child: descend, then rebuild;
      - a leaf: [split], [with_children], re-entered.

      An error is a decline: a split the node layer refuses, or a case a
      well-formed tree never reaches. *)
  let rec frame_inside ~rp (t : tree) ((lo, hi) as range) :
      (tree * tree, Sigs.decline) DR.t =
    if%sat Range.is_equal range t.span then DR.ok (t, replace rp t)
    else
      match t.children with
      | Some (left, right) ->
          let _, mid = left.span in
          if%sat Range.point_strictly_inside mid range then
            if%sat Range.is_equal (mid, hi) right.span then
              let** _, left = frame_inside ~rp:Keep left (lo, mid) in
              let** extracted, left_opt = extract left (lo, mid) in
              match left_opt with
              | None ->
                  DR.error "frame: a rotation leaves nothing outside the window"
              | Some left ->
                  let* right = add_to_the_left right extracted in
                  let* new_self = of_children_s ~left ~right in
                  frame_inside ~rp new_self range
            else
              let** _, right = frame_inside ~rp:Keep right (mid, hi) in
              let** extracted, right_opt = extract right (mid, hi) in
              match right_opt with
              | None ->
                  DR.error "frame: a rotation leaves nothing outside the window"
              | Some right ->
                  let* left = add_to_the_right left extracted in
                  let* new_self = of_children_s ~left ~right in
                  frame_inside ~rp new_self range
          else
            if%sat Range.is_inside range left.span then
              let** w, left = frame_inside ~rp left range in
              let* t' = rebuild rp t ~left ~right in
              DR.ok (w, t')
            else
              if%sat Range.is_inside range right.span then
                let** w, right = frame_inside ~rp right range in
                let* t' = rebuild rp t ~left ~right in
                DR.ok (w, t')
              else DR.error "frame: the window is inside neither child"
      | None ->
          let** left, right = split range t in
          frame_inside ~rp (with_children t ~left ~right) range

  (** [frame_range] (SHeapTree.ml:718-850; [ShapedTree.v] [frame_range]): the
      root grown to the window, then the descent. *)
  let frame_range ~rp (t : tree) range : (tree * tree, Sigs.decline) DR.t =
    let* root = extend_if_needed t range in
    frame_inside ~rp root range

  (** [realign] (SHeapTree.ml:590-604; [ShapedTree.v] [realign]): the same tree,
      every node kept, starting at [start]; each node spans [start + (h - l)],
      reduced, and a right child starts where its realigned left sibling ends.
  *)
  let rec realign (t : tree) start : tree =
    let l, h = t.span in
    let span =
      (start, Engine.Reduction.reduce_lexpr Expr.Infix.(start + (h - l)))
    in
    let children =
      Option.map
        (fun (left, right) ->
          let left = realign left start in
          let _, m = left.span in
          (left, realign right m))
        t.children
    in
    { t with span; children }

  (** [remove_node] (SHeapTree.ml:635; [CanonicalTree.v] [sremove]): the unit
      over the framed window's span. *)
  let remove_node (w : tree) = unit_leaf w.span

  (** [BlockTree.v] [ssplit_suffix]: the tree cut at [p], the part below [p] (if
      any) and the part from [p] on, every parent rebuilt by merge without
      folding. *)
  let rec split_suffix (t : tree) p : (tree option * tree, Sigs.decline) DR.t =
    let lo, hi = t.span in
    if%sat Expr.Infix.(lo == p) then DR.ok (None, t)
    else
      match t.children with
      | None ->
          let++ n1, n2 = tsplit t.node ~lo ~hi ~at:p in
          (Some (leaf n1 (lo, p)), leaf n2 (p, hi))
      | Some (l, r) -> (
          let _, mid = l.span in
          if%sat Expr.Infix.(p < mid) then
            let** lopt, lsuf = split_suffix l p in
            let* suf = branch_no_fold ~left:lsuf ~right:r in
            DR.ok (lopt, suf)
          else
            let** ropt, rsuf = split_suffix r p in
            match ropt with
            | None -> DR.ok (Some l, rsuf)
            | Some r0 ->
                let* pre = branch_no_fold ~left:l ~right:r0 in
                DR.ok (Some pre, rsuf))

  (** What [stop] says of the byte at [ofs], [None] where the byte is outside
      the tree: the descent stops at the first node [stop] answers for, and
      otherwise enters the child holding the byte, as Gillian-C's [get_perm_at]
      does (SHeapTree.ml:969-984). It changes nothing. *)
  let read_byte ~(stop : tnode -> 'a option) (tr : tree) ofs :
      'a option Delayed.t =
    let range = (ofs, Expr.Infix.(ofs + Expr.one_i)) in
    let rec descend (tr : tree) =
      match stop tr.node with
      | Some _ as answer -> Delayed.return answer
      | None -> (
          match tr.children with
          | Some (left, right) ->
              if%sat Range.is_inside range left.span then descend left
              else descend right
          | None -> failwith "BlockTree.read_byte: a leaf with no answer")
    in
    if%sat Range.is_inside range tr.span then descend tr
    else Delayed.return None
end

(** CSE's choices: the block is [\[0, size)], a resource is exclusive, and a
    node carries no permission. *)
module Cse_choices (N : Sigs.NODE) :
  Sigs.BLOCK_CHOICES with type node = N.t and type extent = Expr.t = struct
  type node = N.t
  type extent = Expr.t [@@deriving yojson]

  let pp_extent = Expr.pp
  let extent_of_size size = size
  let upper n = n
  let within n ~lo:_ ~hi = Expr.Infix.(hi <= n)

  (* A bound that is a literal but not an integer, such as Gillian-C's pair
     [{{ lo, hi }}], is ill-shaped. A symbolic bound is an integer by
     assumption, and the produce is false where it cannot be one. *)
  let extent_of_args = function
    | [ (Expr.Lit (Int _) as n) ] -> Some (Delayed.return (Some n))
    | [ (Expr.Lit _ | Expr.EList _ | Expr.ESet _) ] -> None
    | [ n ] ->
        Some
          (Delayed.map
             (Delayed.assume_types [ (n, Type.IntType) ])
             (fun () -> Some n))
    | _ -> None

  let extent_out n = n
  let absent_extent_out = None

  let instantiate = function
    | [ size ] -> Some (size, (Expr.zero_i, size))
    | _ -> None

  let extent_lvars = Expr.lvars
  let extent_alocs = Expr.alocs
  let extent_is_concrete = Expr.is_concrete
  let extent_substitution ~le_subst n = le_subst n
  let exclusive = true
  let keep_unowned_tree = false
  let windows_not_empty = false
  let consume_as_access = false

  (* A class list ([Node.defined_class_expr]) is one more in, of an array or a
     part. *)
  let n_ins (p : Sigs.node_pred) ~given =
    let n =
      match p with
      | Single -> 1
      | Array -> 2
      | Part -> 3
      | Hole | Zeros -> 1
    in
    match p with
    | (Array | Part) when given = n + 2 -> n + 1
    | _ -> n

  let describes _ = false
  let permissions = None

  (* A consume's miss has no fix: the matcher recovers from it by unfolding, and
     no fix stands in for a resource a specification asks for. *)
  let fixed_as (use : Sigs.use) (_ : Sigs.held) =
    match use with
    | Reading -> Some `Load
    | Writing -> Some `Store
    | Taking _ -> None

  (** The values a fix produces at a chunk, as Gillian-C's values are written,
      each with the type of its fresh variables and the facts it states
      ([BiAbductionFixes.v] [single_fixes]: the value is of the chunk's kind):
      an integer of the chunk's type, in the chunk's range; at the 64-bit
      chunks, which are the pointer chunk here, a pointer first and then such an
      integer. The range is the test a load at the chunk branches on
      ([ByteArith.in_range], CSE's [sin_range]), so the load the fix is for
      reads the integer as it is. A capability's chunk has no fix. The pointer
      is any pointer, as Gillian-C's fix writes one
      ([Gillian-C/lib/MonadicSMemory.ml] [get_fixes]): a fresh location
      variable, an object, and a fresh offset, an integer, whose range the
      memory above states ([CseMemory.fix_facts]). A float has no range. *)
  let fix_values chunk : (Expr.t * (Expr.t * Type.t) list * Expr.t list) list =
    let typed ty gil_ty =
      let x = Expr.LVar (LVar.alloc ()) in
      (Expr.EList [ Expr.string ty; x ], [ (x, gil_ty) ], x)
    in
    let ranged ty =
      let v, types, x = typed ty Type.IntType in
      (v, types, [ ByteArith.in_range chunk x ])
    in
    let unranged ty gil_ty =
      let v, types, _ = typed ty gil_ty in
      (v, types, [])
    in
    match (chunk : Chunk.t) with
    | Mint64 | Mptr ->
        let l = Expr.LVar (LVar.alloc ()) in
        let o = Expr.LVar (LVar.alloc ()) in
        [
          (Expr.EList [ l; o ], [ (l, Type.ObjectType); (o, Type.IntType) ], []);
          ranged VTypes.long_type;
        ]
    | Mfloat32 -> [ unranged VTypes.single_type Type.NumberType ]
    | Mfloat64 -> [ unranged VTypes.float_type Type.NumberType ]
    | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned | Mint32 ->
        [ ranged VTypes.int_type ]
    | Mcap _ -> []

  (** The cells an access lacks, one alternative per list, each with the types
      of the fresh variables it introduces: a load's cells as a [single] of a
      fresh value, with the value's facts ([fix_values]); a store's also as
      undefined bytes ([BiAbductionFixes.v] [miss_fixes]). A fact travels as the
      typing of the formula at [BooleanType], as the memory above writes its own
      ([CseMemory.get_fixes]). *)
  let access_fixes access ~ofs chunk =
    let singles =
      List.map
        (fun (v, types, facts) ->
          [
            Fix.core_pred Sigs.Single
              [ ofs; Expr.string (Chunk.to_string chunk) ]
              [ v ];
            Fix.types types;
          ]
          @
          match facts with
          | [] -> []
          | _ -> [ Fix.types (List.map (fun f -> (f, Type.BooleanType)) facts) ])
        (fix_values chunk)
    in
    let hi = Expr.Infix.(ofs + Expr.int (Chunk.size chunk)) in
    match access with
    | `Load -> singles
    | `Store -> singles @ [ [ Fix.core_pred Sigs.Hole [ ofs; hi ] [] ] ]

  (** The two ways to own [\[lo, hi)] with unknown contents: undefined bytes, or
      a byte array of fresh contents, at [int8unsigned] ([BiAbductionFixes.v]
      [byte_chunk], [span_fixes]). *)
  let window_fixes ~lo ~hi =
    let xs = Expr.LVar (LVar.alloc ()) in
    [
      [ Fix.core_pred Sigs.Hole [ lo; hi ] [] ];
      [
        Fix.core_pred Sigs.Array
          [
            lo;
            Expr.Infix.(hi - lo);
            Expr.string (Chunk.to_string Mint8unsigned);
          ]
          [ xs ];
        Fix.types [ (xs, Type.ListType) ];
      ];
    ]

  (** The bound, fresh. *)
  let extent_fixes () =
    let n = Expr.LVar (LVar.alloc ()) in
    [ (n, [ (n, Type.IntType) ]) ]
end

(** The block: a tree and a bound, with the choices [C]. *)
module Make_block (N : Sigs.NODE) (C : Sigs.BLOCK_CHOICES with type node = N.t) =
struct
  include Make_tree (N)
  open Delayed.Syntax

  (** {1 The block} *)

  (** [option tree * option bound] ([BlockTree.v] [smm_t]). *)
  type t = { bound : C.extent option; root : tree option } [@@deriving yojson]

  type subtree = tree

  let pp fmt { bound; root } =
    Fmt.pf fmt "@[<v>BOUND: %a@,%a@]"
      (Fmt.option ~none:(Fmt.any "none") C.pp_extent)
      bound
      (Fmt.option ~none:(Fmt.any "NO TREE") pp_tree)
      root

  type access = Load | Store [@@deriving show, yojson]

  (** Why a window is not all owned: ["size"] when no bound is held, ["cell"]
      when one is ([ShapedTree.v] [miss_reason]). *)
  type miss_reason = Size | Cell [@@deriving show, yojson]

  type err_t =
    | Missing_cells of {
        reason : miss_reason;
        access : access;
        ofs : Expr.t;
        chunk : Chunk.t;
      }
        (** A load or store whose window is not all owned: CSE's outs
            [["miss"; "size"|"cell"; "load"|"store"; ofs; chunk]]. *)
    | Missing_window of { lo : Expr.t; hi : Expr.t }
        (** A move's window not all owned: [["miss"; "cell"]]. *)
    | Out_of_bounds of { lo : Expr.t; hi : Expr.t }
        (** A window past the held bound. *)
    | Missing_resource of { pred : string; window : (Expr.t * Expr.t) option }
        (** A consume that finds its resource absent: no tree, a window not
            inside the tree or not wholly owned, or no bound. Gillian-C's
            [MissingResource] for a consume ([SHeapTree.ml:1255-1272]): the
            resource may be held in a folded predicate, which the matcher may
            unfold to find it. *)
    | Misaligned of { ofs : Expr.t; chunk : Chunk.t }
    | Unknown_chunk of string
    | Ill_shaped_args of string
    | Valid_pointer_no_bound
        (** a miss: the bound is not held, and the block holds neither the byte
            at the offset nor, for the weak test, the one before it
            ([ValidEntry.v] [TV_miss]) *)
    | Valid_pointer_args of Expr.t list  (** an error *)
    | Abort of string  (** The model declines: no fix repairs it. *)
  [@@deriving show, yojson]

  let classify : err_t -> Sigs.failure = function
    | Missing_cells _
    | Missing_window _
    | Missing_resource _
    | Valid_pointer_no_bound -> Miss
    | Out_of_bounds _
    | Misaligned _
    | Unknown_chunk _
    | Ill_shaped_args _
    | Valid_pointer_args _ -> Error
    | Abort _ -> Abort

  let abort d = DR.error (Abort d)

  (** [Current_permission] and [Drop_permission] are actions only where the
      nodes carry a permission ([C.permissions]). *)
  type action =
    | Load_action
    | Store_action
    | Valid_pointer of bool
    | Current_permission
    | Drop_permission

  type pred = Node_pred of Sigs.node_pred | Bounds_pred [@@deriving yojson]

  let action_to_str = function
    | Load_action -> "load"
    | Store_action -> "store"
    | Valid_pointer false -> "validpointer"
    | Valid_pointer true -> "weakvalidpointer"
    | Current_permission -> "getcurperm"
    | Drop_permission -> "dropperm"

  let action_from_str = function
    | "load" -> Some Load_action
    | "store" -> Some Store_action
    | "validpointer" -> Some (Valid_pointer false)
    | "weakvalidpointer" -> Some (Valid_pointer true)
    | "getcurperm" when Option.is_some C.permissions -> Some Current_permission
    | "dropperm" when Option.is_some C.permissions -> Some Drop_permission
    | _ -> None

  let is_valid_pointer = function
    | Valid_pointer _ -> true
    | Load_action | Store_action | Current_permission | Drop_permission -> false

  let pred_to_str = function
    | Node_pred Single -> "single"
    | Node_pred Array -> "array"
    | Node_pred Part -> "part"
    | Node_pred Hole -> "hole"
    | Node_pred Zeros -> "zeros"
    | Bounds_pred -> "bounds"

  let pred_from_str = function
    | "single" -> Some (Node_pred Single)
    | "array" -> Some (Node_pred Array)
    | "part" -> Some (Node_pred Part)
    | "hole" -> Some (Node_pred Hole)
    | "zeros" -> Some (Node_pred Zeros)
    | "bounds" -> Some Bounds_pred
    | _ -> None

  let list_actions () =
    [
      (Valid_pointer false, [ "ofs" ], [ "valid" ]);
      (Valid_pointer true, [ "ofs" ], [ "valid" ]);
      (Load_action, [ "chunk"; "ofs" ], [ "value" ]);
      (Store_action, [ "chunk"; "ofs"; "value" ], []);
    ]

  let list_preds () =
    [
      (Node_pred Single, [ "ofs"; "chunk" ], [ "value" ]);
      (Node_pred Array, [ "ofs"; "count"; "chunk" ], [ "values" ]);
      (Node_pred Part, [ "ofs"; "chunk"; "from"; "upto" ], [ "value" ]);
      (Node_pred Hole, [ "lo"; "hi" ], []);
      (Node_pred Zeros, [ "lo"; "hi" ], []);
      (Bounds_pred, [], [ "size" ]);
    ]

  let empty () = { bound = None; root = None }

  (** Neither a bound nor an owned address ([ShapedStack.v] [perm_empty] without
      the level). *)
  let is_empty { bound; root } =
    Option.is_none bound
    &&
    match root with
    | None -> true
    | Some r -> is_unit r.node

  let bound s = s.bound

  (** A tree that owns nothing is no tree ([CanonicalTree.v]: the canonical form
      of a state owning nothing has no tree; [cc_node_all]), unless
      [C.keep_unowned_tree]. *)
  let root_of (t : tree) =
    if is_unit t.node && not C.keep_unowned_tree then None else Some t

  (** {1 Allocation} *)

  (** [BlockTree.v] [sinit_rel]: a size that is not positive gives the bound 0
      and no tree ([sinit_zero]; [Z.to_nat] sends a negative size to 0); a
      positive one gives one leaf of fresh content over [\[0, size)] under the
      bound [size] ([sinit_pos]). *)
  let alloc ~size : t Delayed.t =
    if%sat Expr.Infix.(size <= Expr.zero_i) then
      Delayed.return
        { bound = Some (C.extent_of_size Expr.zero_i); root = None }
    else
      Delayed.return
        {
          bound = Some (C.extent_of_size size);
          root = Some (leaf (Owned (N.init ~size)) (Expr.zero_i, size));
        }

  (** An allocation that does not branch: for CSE, the positive case of [alloc].
  *)
  let instantiate args =
    match C.instantiate args with
    | Some (extent, ((lo, hi) as window)) ->
        let size = Expr.Infix.(hi - lo) in
        ( {
            bound = Some extent;
            root = Some (leaf (Owned (N.init ~size)) window);
          },
          [] )
    | None ->
        Fmt.failwith "CSE BlockTree: instantiate: ill-shaped arguments %a"
          (Fmt.Dump.list Expr.pp) args

  (** {1 Load and store}

      ([BlockTree.v] [sbt_eval]; [ShapedTree.v] [lookup_step], [mutate_step]) *)

  let miss_reason t =
    match t.bound with
    | None -> Size
    | Some _ -> Cell

  (** What a block that holds no tree holds. *)
  let held_without_tree t : Sigs.held = if is_empty t then No_block else No_tree

  let held_of_qty : qty -> Sigs.held = function
    | Totally -> None_of_it
    | Partially -> Part_of_it

  (** The failure of a load or a store whose window is not all owned: the cells,
      where [C] has a fix for what is found of them. *)
  let missing_access t ~(use : Sigs.use) ~found ~ofs ~hi chunk =
    match C.fixed_as use found with
    | Some access ->
        let access =
          match access with
          | `Load -> Load
          | `Store -> Store
        in
        DR.error (Missing_cells { reason = miss_reason t; access; ofs; chunk })
    | None ->
        DR.error
          (Missing_resource
             { pred = pred_to_str (Node_pred Single); window = Some (ofs, hi) })

  (** The tests before the window, in [sbt_eval]'s order: the node's alignment,
      then the bound when one is held. Without a bound there is no bound test.
      The alignment test is the one [--assume-aligned] cuts ([Cuts.aligned]). *)
  let access_window t ~chunk ~ofs k =
    let hi = Expr.Infix.(ofs + Expr.int (Chunk.size chunk)) in
    Cuts.branch ~flag:Cuts.aligned ~pass_is_then:true (N.aligned ofs chunk)
      ~then_:(fun () ->
        match t.bound with
        | None -> k hi
        | Some n ->
            if%sat C.within n ~lo:ofs ~hi then k hi
            else DR.error (Out_of_bounds { lo = ofs; hi }))
      ~else_:(fun () -> DR.error (Misaligned { ofs; chunk }))

  (** Lookup ([sbe_lookup_*]): frame the window keeping nodes (Gillian-C's
      [load], SHeapTree.ml:918-940). A window not all owned misses, the state
      unchanged; a window outside the tree is framed after [extend_if_needed]
      and found not owned, as [ShapedTree.v] [root_load] does. An owned window
      is read by the node layer, whose decline is an abort; the tree after is
      the framed one. *)
  let load t ~chunk ~ofs : (t * Expr.t, err_t) DR.t =
    access_window t ~chunk ~ofs @@ fun hi ->
    let miss found = missing_access t ~use:Reading ~found ~ofs ~hi chunk in
    match t.root with
    | None -> miss (held_without_tree t)
    | Some root -> (
        let* r = frame_range ~rp:Keep root (ofs, hi) in
        match r with
        | Error d -> abort d
        | Ok (framed, root') -> (
            match framed.node with
            | NotOwned qty -> miss (held_of_qty qty)
            | Owned n -> (
                let* v = N.load n ~lo:ofs ~hi ~chunk in
                match v with
                | Ok v -> DR.ok ({ t with root = Some root' }, v)
                | Error d -> abort d)))

  (** What is left at the window [w] by an operation that writes [w'] there.
      Where the nodes carry a permission, a window that is not owned stays: the
      operation misses, and its parents are rebuilt over what they held, so that
      the path learns nothing of a write that is not made (Gillian-C's
      replacement fails before it rebuilds a parent, SHeapTree.ml:943-967,
      1476-1480). *)
  let write_over (w : tree) w' =
    match (w.node, C.permissions) with
    | NotOwned _, Some _ -> w
    | _ -> w' ()

  (** The leaf a store leaves where it finds [w], of the node [n] it writes. *)
  let stored_over (w : tree) n =
    write_over w (fun () ->
        match (w.node, C.permissions) with
        | Owned old, Some p -> leaf (Owned (p.inherit_from ~old n)) w.span
        | _ -> leaf (Owned n) w.span)

  (** Whether the nodes let the window [w] be written. *)
  let writable (w : tree) =
    match (w.node, C.permissions) with
    | Owned n, Some p -> p.writable n
    | _ -> true

  (** Mutate ([sbe_mutate_*]): the node layer builds the stored node first; the
      window is framed once with that leaf as the replacement and the path
      rebuilt by [of_children] (Gillian-C's [store], SHeapTree.ml:943-967), and
      the outcome is read off the node the frame found. When the node layer
      declines the value, the window is framed only to classify: owned aborts,
      not owned misses. *)
  let store t ~chunk ~ofs ~value : (t, err_t) DR.t =
    access_window t ~chunk ~ofs @@ fun hi ->
    let miss found = missing_access t ~use:Writing ~found ~ofs ~hi chunk in
    match t.root with
    | None -> miss (held_without_tree t)
    | Some root -> (
        let* encoded = N.store ~chunk value in
        match encoded with
        | Ok n' -> (
            let rp = Merge (fun w -> stored_over w n') in
            let* r = frame_range ~rp root (ofs, hi) in
            match r with
            | Error d -> abort d
            | Ok ({ node = NotOwned qty; _ }, _) -> miss (held_of_qty qty)
            | Ok (framed, root') ->
                if writable framed then DR.ok { t with root = Some root' }
                else abort "store: the permission does not let it write")
        | Error d -> (
            let* r = frame_range ~rp:Keep root (ofs, hi) in
            match r with
            | Error d' -> abort d'
            | Ok ({ node = NotOwned qty; _ }, _) -> miss (held_of_qty qty)
            | Ok _ -> abort d))

  (** A chunk argument: a string literal naming a chunk the node knows. A
      literal that is not a string is ill-shaped; anything else is not decided
      here and aborts ([sbe_lookup_abort_str]). *)
  let chunk_arg action = function
    | Expr.Lit (String s) -> (
        match N.chunk_of_string s with
        | Some chunk -> Ok chunk
        | None -> Error (Unknown_chunk s))
    | Expr.Lit _ ->
        Error (Ill_shaped_args (action ^ ": the chunk is not a string"))
    | _ -> Error (Abort (action ^ ": the chunk is not a literal"))

  (** Whether the tree owns the byte at [ofs] ([BlockView.view_cell] is [Some]).
      A node's constructor says whether its whole span is owned, so the descent
      ([read_byte]) stops at the first node that is not partly owned. It reads
      no node. *)
  let owns_byte t ofs : bool Delayed.t =
    let stop = function
      | Owned _ -> Some true
      | NotOwned Totally -> Some false
      | NotOwned Partially -> None
    in
    match t.root with
    | None -> Delayed.return false
    | Some tr ->
        let+ owned = read_byte ~stop tr ofs in
        Option.value ~default:false owned

  (** The permission of the byte at [ofs], a miss where the tree does not own it
      (Gillian-C's [Tree.get_perm_at], SHeapTree.ml:969-984): the descent stops
      at the first node whose bytes all have one permission. *)
  let permission_in (p : (N.t, C.extent) Sigs.permissions) tr ofs :
      (string, err_t) DR.t =
    let stop = function
      | NotOwned Totally -> Some None
      | NotOwned Partially -> None
      | Owned n -> Option.map Option.some (p.exact n)
    in
    let* found = read_byte ~stop tr ofs in
    match Option.join found with
    | Some name -> DR.ok name
    | None -> DR.error Valid_pointer_no_bound

  (** The permission of the byte at [ofs] of the block, none past the bound
      (Gillian-C's [get_perm_at], SHeapTree.ml:1171-1186). *)
  let current_permission p t ofs : (string option, err_t) DR.t =
    let held () =
      match t.root with
      | None -> DR.error Valid_pointer_no_bound
      | Some tr ->
          let++ name = permission_in p tr ofs in
          Some name
    in
    match t.bound with
    | None -> held ()
    | Some n ->
        if%sat C.within n ~lo:ofs ~hi:Expr.Infix.(ofs + Expr.one_i) then held ()
        else DR.ok None

  (** Whether a pointer at [ofs] is weakly valid, by the permissions of the byte
      there and of the one before (Gillian-C's [weak_valid_pointer],
      SHeapTree.ml:986-995 and 1188-1202). Every permission is at least
      [Nonempty], so a byte that has one is valid. *)
  let weakly_valid_by_permission (p : (N.t, C.extent) Sigs.permissions) t ofs :
      (bool, err_t) DR.t =
    let held () =
      match t.root with
      | None -> DR.error Valid_pointer_no_bound
      | Some tr -> (
          let* here = permission_in p tr ofs in
          match here with
          | Ok _ -> DR.ok true
          | Error _ ->
              let++ _ = permission_in p tr Expr.Infix.(ofs - Expr.one_i) in
              true)
    in
    match t.bound with
    | None -> held ()
    | Some n -> if%sat p.outside n ofs then DR.ok false else held ()

  (* [svalid_at] ([ValidEntry.v]): weakly valid at [o] when the block is
     not empty and [o <= size]; strictly valid when [o < size]. The answer is
     the comparison, with no branch. *)
  let valid_at ~bound ~ofs ~weak =
    let open Expr.Infix in
    if weak then Expr.zero_i < bound && ofs <= bound else ofs < bound

  (* [validpointer] and [weakvalidpointer] ([ValidEntry.v], [Tree_Valid]):
     from the bound, or, without it, [true] where the block holds the byte at
     the offset, as CompCert's [valid_pointer] at that byte, since a byte the
     block holds lies below the bound held elsewhere; the weak test also takes
     the byte before the offset, as [weak_valid_pointer] does. *)
  let valid_pointer_by_bound t ~weak args : (t * Expr.t list, err_t) DR.t =
    match t.bound with
    | None -> (
        match args with
        | [ ofs ] ->
            let true_ = DR.ok (t, [ Expr.true_ ]) in
            let* here = owns_byte t ofs in
            if here then true_
            else if not weak then DR.error Valid_pointer_no_bound
            else
              let* before = owns_byte t Expr.Infix.(ofs - Expr.one_i) in
              if before then true_ else DR.error Valid_pointer_no_bound
        | _ -> DR.error Valid_pointer_no_bound)
    | Some bound -> (
        match args with
        | [ ofs ] -> DR.ok (t, [ valid_at ~bound:(C.upper bound) ~ofs ~weak ])
        | _ -> DR.error (Valid_pointer_args args))

  let valid_pointer t ~weak args : (t * Expr.t list, err_t) DR.t =
    match (C.permissions, args) with
    | Some p, [ ofs ] when weak ->
        let++ valid = weakly_valid_by_permission p t ofs in
        (t, [ Expr.bool valid ])
    | _ -> valid_pointer_by_bound t ~weak args

  (** The name of the permission at an offset, ["None"] where there is none. *)
  let execute_current_permission t args : (t * Expr.t list, err_t) DR.t =
    match (C.permissions, args) with
    | Some p, [ ofs ] ->
        let++ name = current_permission p t ofs in
        (t, [ Expr.string (Option.value ~default:"None" name) ])
    | _ -> DR.error (Valid_pointer_args args)

  (** Every byte of [\[lo, hi)] given the permission [name] (Gillian-C's
      [drop_perm], SHeapTree.ml:997-1025 and 1224-1233): the window is held, and
      every byte of it may be freed. It is not tested against the bound. *)
  let drop_permission (p : (N.t, C.extent) Sigs.permissions) t ~lo ~hi name :
      (t, err_t) DR.t =
    let rec dropped (w : tree) =
      let node =
        match w.node with
        | Owned n -> Owned (p.drop name n)
        | n -> n
      in
      let children =
        Option.map (fun (l, r) -> (dropped l, dropped r)) w.children
      in
      { w with node; children }
    in
    let may_drop (w : tree) =
      match w.node with
      | Owned n -> p.freeable n
      | NotOwned _ -> false
    in
    let window w = if may_drop w then dropped w else w in
    match t.root with
    | None -> DR.error (Missing_window { lo; hi })
    | Some root -> (
        let rp = Rejoin { window; parent = p.rejoin } in
        let* r = frame_range ~rp root (lo, hi) in
        match r with
        | Error d -> abort d
        | Ok ({ node = NotOwned _; _ }, _) ->
            DR.error (Missing_window { lo; hi })
        | Ok (w, root') ->
            if may_drop w then DR.ok { t with root = Some root' }
            else abort "dropperm: the permission is too low")

  let execute_drop_permission t args : (t * Expr.t list, err_t) DR.t =
    match (C.permissions, args) with
    | Some p, [ lo; hi; Expr.Lit (String name) ] ->
        let++ t' = drop_permission p t ~lo ~hi name in
        (t', [])
    | _ -> DR.error (Ill_shaped_args "dropperm: expects [lo; hi; permission]")

  let execute_action action t args : (t * Expr.t list, err_t) DR.t =
    match (action, args) with
    | Valid_pointer weak, _ -> valid_pointer t ~weak args
    | Current_permission, _ -> execute_current_permission t args
    | Drop_permission, _ -> execute_drop_permission t args
    | Load_action, [ chunk; ofs ] -> (
        match chunk_arg "load" chunk with
        | Error e -> DR.error e
        | Ok chunk ->
            let++ t', v = load t ~chunk ~ofs in
            (t', [ v ]))
    | Store_action, [ chunk; ofs; value ] -> (
        match chunk_arg "store" chunk with
        | Error e -> DR.error e
        | Ok chunk ->
            let++ t' = store t ~chunk ~ofs ~value in
            (t', []))
    | Load_action, _ -> DR.error (Ill_shaped_args "load: expects [chunk; ofs]")
    | Store_action, _ ->
        DR.error (Ill_shaped_args "store: expects [chunk; ofs; value]")

  (** {1 Produce}

      ([CanonicalTree.v] [produce_res_c]) *)

  (** [cp_bounds]/[cp_bounds_cut]: a bound produced onto a block holding none. A
      tree ending at or below it stays; a tree reaching past it is cut at the
      bound when the part past it owns nothing, and otherwise the resource is
      false. A bound already held makes the produce false (the bound is
      exclusive). *)
  let produce_bound t extent : t Delayed.t =
    let n = C.upper extent in
    match (t.bound, t.root) with
    | Some _, _ -> Delayed.vanish ()
    | None, None -> Delayed.return { t with bound = Some extent }
    | None, Some root -> (
        let tlo, thi = root.span in
        if%sat Expr.Infix.(thi <= n) then
          Delayed.return { t with bound = Some extent }
        else
          if%sat Expr.Infix.(n <= tlo) then Delayed.vanish ()
          else
            let* r = split_suffix root n in
            match r with
            | Ok (Some pre, suf) when is_unit suf.node ->
                Delayed.return { bound = Some extent; root = root_of pre }
            | _ -> Delayed.vanish ())

  (** What [bounds] states of the bound: where a resource is not exclusive, it
      replaces the one held. *)
  let set_bound t (extent : C.extent option) : t Delayed.t =
    if not C.exclusive then Delayed.return { t with bound = extent }
    else
      match extent with
      | Some extent -> produce_bound t extent
      | None -> Delayed.return t

  (** Under a held bound a produced window ends at or below it, as Gillian-C's
      producers learn [is_inside range bounds] (SHeapTree.ml:1285-1289): the
      state relates to no memory where it does not. *)
  let learned_in_bound t (lo, hi) =
    match t.bound with
    | None -> []
    | Some b -> [ C.within b ~lo ~hi ]

  (** Put a subtree over [\[lo, hi)] into the block's tree: Gillian-C's
      [prod_node] (SHeapTree.ml:859), [frame_range] with the subtree as the
      replacement and [of_children] as the rebuild. The window it replaces must
      hold no cell ([CanonicalTree.v] [cp_node]: the resources are exclusive),
      so a frame that finds anything but the unit, or declines (which happens
      only on an owned leaf), makes the produce false. Onto no tree the subtree
      is the tree, as Gillian-C's [create_root] (SHeapTree.ml:650) starts the
      root at the resource's range. Where [exclusive] is false, the subtree
      replaces the cells the window holds. *)
  let graft ~exclusive ~learned t (sub : tree) : t Delayed.t =
    match t.root with
    | None -> Delayed.return ~learned { t with root = Some sub }
    | Some root -> (
        let* r = frame_range ~rp:(Merge (fun _ -> sub)) root sub.span in
        match r with
        | Ok (w, root') when is_unit w.node || not exclusive ->
            Delayed.return ~learned { t with root = Some root' }
        | _ -> Delayed.vanish ())

  (** A node resource: the node layer builds the leaf and its end; an empty
      window is false; the leaf is grafted. *)
  let produce_node p t ~lo ~ins ~outs : t Delayed.t =
    let* n, hi = N.produce p ~lo ~ins ~outs in
    let put () =
      graft ~exclusive:C.exclusive
        ~learned:(learned_in_bound t (lo, hi))
        t
        (leaf (Owned n) (lo, hi))
    in
    if C.windows_not_empty then put ()
    else if%sat Expr.Infix.(lo < hi) then put () else Delayed.vanish ()

  let rec split_list n l =
    if n = 0 then Some ([], l)
    else
      match l with
      | [] -> None
      | x :: r -> Option.map (fun (a, b) -> (x :: a, b)) (split_list (n - 1) r)

  let ill_shaped pred args =
    Fmt.failwith "CSE BlockTree: produce %s with %a" (pred_to_str pred)
      (Fmt.Dump.list Expr.pp) args

  (** Arguments without the resource's shape raise (Gillian-C's
      [fail_ungracefully], [Gillian-C/lib/MonadicSMemory.ml:418]): a count other
      than the resource's, or a bound [C.extent_of_args] refuses. *)
  let produce pred t args : t Delayed.t =
    match (pred, args) with
    | Bounds_pred, _ -> (
        match C.extent_of_args args with
        | None -> ill_shaped pred args
        | Some extent ->
            let* extent = extent in
            set_bound t extent)
    | Node_pred p, lo :: rest -> (
        match split_list (C.n_ins p ~given:(List.length rest)) rest with
        | Some (ins, outs) -> produce_node p t ~lo ~ins ~outs
        | None -> ill_shaped pred args)
    | _ -> ill_shaped pred args

  (** {1 Consume}

      ([CanonicalTree.v] [consume_res_c]): a resource absent from the block is a
      miss ([Missing_resource]), any other failure aborts. CSE aborts on both; a
      miss lets the matcher unfold a predicate that holds the resource, as
      Gillian-C's consumers do. *)

  let in_bound t ~lo ~hi k =
    match t.bound with
    | None -> k ()
    | Some n ->
        if%sat C.within n ~lo ~hi then k ()
        else DR.error (Out_of_bounds { lo; hi })

  (** The chunk among a node resource's ins. *)
  let chunk_in (p : Sigs.node_pred) ins =
    match (p, ins) with
    | (Single | Part), Expr.Lit (String chunk) :: _
    | Array, _ :: Expr.Lit (String chunk) :: _ -> N.chunk_of_string chunk
    | _ -> None

  (** [cc_node]/[cc_node_all]: the window's end is fixed by the ins before the
      cut ([srm_hi]); an empty window aborts and a window not inside the tree
      misses ([cc_abort_window]); the window is framed with [remove_node] and
      [of_children] (Gillian-C's [cons_node], SHeapTree.ml:852); a window not
      wholly owned misses; the node layer reads the resource off the framed
      window's node, a decline aborting; a tree left owning nothing is dropped
      ([root_of]). Where [C.consume_as_access], the window is tested against the
      bound and framed after [extend_if_needed], and misses where it is not
      wholly owned. *)
  let consume_node p t ~lo ~ins : (t * Expr.t list, err_t) DR.t =
    let name = pred_to_str (Node_pred p) in
    match N.rm_hi p ~lo ~ins with
    | None -> abort (name ^ ": ill-formed ins")
    | Some hi -> (
        let missing found =
          match (C.fixed_as (Taking p) found, chunk_in p ins) with
          | Some _, Some chunk ->
              missing_access t ~use:(Taking p) ~found ~ofs:lo ~hi chunk
          | _ ->
              DR.error
                (Missing_resource { pred = name; window = Some (lo, hi) })
        in
        (* A resource over an empty window is false, so no unfold finds it. *)
        let absent found =
          if C.windows_not_empty then missing found
          else
            if%sat Expr.Infix.(lo < hi) then missing found
            else abort (name ^ ": the window is empty")
        in
        let take r =
          match r with
          | Error d -> abort d
          | Ok (win, root') -> (
              match win.node with
              | NotOwned qty -> missing (held_of_qty qty)
              | Owned n -> (
                  let* outs = N.consume p n ~lo ~hi ~ins in
                  match outs with
                  | Error d -> abort d
                  | Ok outs -> DR.ok ({ t with root = root_of root' }, outs)))
        in
        let rp = Merge remove_node in
        if C.consume_as_access then
          in_bound t ~lo ~hi @@ fun () ->
          match t.root with
          | None -> absent (held_without_tree t)
          | Some root ->
              let* r = frame_range ~rp root (lo, hi) in
              take r
        else
          match t.root with
          | None -> absent (held_without_tree t)
          | Some root ->
              let tlo, thi = root.span in
              if%sat Expr.Infix.(lo < hi && tlo <= lo && hi <= thi) then
                let* r = frame_inside ~rp root (lo, hi) in
                take r
              else absent None_of_it)

  (** [cc_bounds]: the bound, when held; a bound not held misses. *)
  let consume pred t ins : (t * Expr.t list, err_t) DR.t =
    match (pred, ins) with
    | Bounds_pred, [] -> (
        match (t.bound, C.absent_extent_out) with
        | None, Some out when not (is_empty t) -> DR.ok (t, [ out ])
        | None, _ ->
            DR.error (Missing_resource { pred = "bounds"; window = None })
        | Some n, _ -> DR.ok ({ t with bound = None }, [ C.extent_out n ]))
    | Node_pred p, lo :: ins -> consume_node p t ~lo ~ins
    | _ -> abort (pred_to_str pred ^ ": ill-formed ins")

  (** {1 The move's two windows}

      ([BlockTree.v] [sbt_load_subtree], [sbt_store_subtree]; [ShapedTree.v]
      [load_subtree_step], [store_subtree_step]) *)

  (** The source: the window framed keeping nodes, handed over as it sits in the
      tree (after a straddle, the rotated subtree); the block is unchanged
      (Gillian-C's [move], SHeapTree.ml:1456-1469). *)
  let load_subtree t ~lo ~hi : (subtree, err_t) DR.t =
    in_bound t ~lo ~hi @@ fun () ->
    match t.root with
    | None -> DR.error (Missing_window { lo; hi })
    | Some root -> (
        let* r = frame_range ~rp:Keep root (lo, hi) in
        match r with
        | Error d -> abort d
        | Ok (w, _) ->
            if towned w.node then DR.ok w
            else DR.error (Missing_window { lo; hi }))

  (** The destination: the window of the payload's width at [lo] framed with the
      payload realigned to [lo] as the replacement and [of_children] as the
      rebuild; the overwritten window must be owned (Gillian-C's [move],
      SHeapTree.ml:1470-1484). *)
  let store_subtree t ~lo (w : subtree) : (t, err_t) DR.t =
    let wlo, whi = w.span in
    let hi = Engine.Reduction.reduce_lexpr Expr.Infix.(lo + (whi - wlo)) in
    in_bound t ~lo ~hi @@ fun () ->
    match t.root with
    | None -> DR.error (Missing_window { lo; hi })
    | Some root -> (
        let rp = Merge (fun cur -> write_over cur (fun () -> realign w lo)) in
        let* r = frame_range ~rp root (lo, hi) in
        match r with
        | Error d -> abort d
        | Ok (cur, root') ->
            if towned cur.node then DR.ok { t with root = Some root' }
            else DR.error (Missing_window { lo; hi }))

  (** One leaf of zeros, by the resource of its zeros ([TreeZeros.v]
      [Tree_Zeros]). *)
  let zeros_subtree ~size =
    let+ node, hi = N.produce Zeros ~lo:Expr.zero_i ~ins:[ size ] ~outs:[] in
    leaf (Owned node) (Expr.zero_i, hi)

  (** A window here is a subtree and nothing else: a move gives no value. *)
  let mark_subtree _ = None

  (** {1 [free]'s test and its report} *)

  (** [ShapedTree.v] [tree_pieces]: the tree's pieces left to right, entering
      only partly owned branches; any other node is owned at every address it
      spans or at none. *)
  let rec tree_pieces (t : tree) acc =
    match (t.node, t.children) with
    | NotOwned Partially, Some (l, r) -> tree_pieces l (tree_pieces r acc)
    | node, _ -> (fst t.span, snd t.span, towned node) :: acc

  (** [BlockView.v] [pieces_runs]: adjacent pieces not held as one run. *)
  let rec pieces_runs = function
    | [] -> []
    | (_, _, true) :: ps -> pieces_runs ps
    | (lo, hi, false) :: ps -> (
        match (ps, pieces_runs ps) with
        | (_, _, false) :: _, (_, hi') :: rs -> (lo, hi') :: rs
        | _, rs -> (lo, hi) :: rs)

  (** [BlockView.v] [pieces_strip]: without a bound, nothing after the last held
      piece is a gap. *)
  let rec pieces_strip = function
    | [] -> []
    | p :: ps -> (
        match (pieces_strip ps, p) with
        | [], (_, _, false) -> []
        | w, _ -> p :: w)

  (** [BlockView.v] [pieces_extend]: the last piece reaching [e]. *)
  let rec pieces_extend ps e =
    match ps with
    | [] -> []
    | [ (lo, _, o) ] -> [ (lo, e, o) ]
    | p :: ps -> p :: pieces_extend ps e

  let last_owned ps =
    match List.rev ps with
    | (_, _, o) :: _ -> o
    | [] -> true

  (** The space below the tree, [\[0, lo)], as a piece not held when it is not
      empty ([ShapedTree.v] [block_pieces]). The tree starts at the start of the
      first resource produced into it, so this is a comparison unless [lo] is a
      literal; offsets are never negative, so its negation is [lo == 0]. *)
  let lead_piece (tr : tree) : ((Expr.t * Expr.t * bool) list * bool) Delayed.t
      =
    let lo, _ = tr.span in
    if%sat Expr.Infix.(Expr.zero_i < lo) then
      Delayed.return ([ (Expr.zero_i, lo, false) ], false)
    else Delayed.return ~learned:[ Expr.Infix.(lo == Expr.zero_i) ] ([], true)

  let report ~bound_missing gaps : (unit, Sigs.free_report) result =
    Error { Sigs.bound_missing; gaps }

  (** The report under a bound [n] for a tree not covering it ([ShapedTree.v]
      [free_gaps]; symbolically [BlockTree.v] [sfree_gaps]). A last piece not
      held runs to the bound. After a held last piece the space up to the bound
      is one more gap: decided non-empty when the root is owned and the tree
      starts at 0, since the tree then does not reach the bound ([stail] with
      [nexcl]); otherwise a comparison, [hi < n] against [hi == n]. *)
  let gaps_under tr n ~root_owned : (unit, Sigs.free_report) result Delayed.t =
    let _, hi = tr.span in
    let* lead, starts_at_zero = lead_piece tr in
    let ps = lead @ tree_pieces tr [] in
    if not (last_owned ps) then
      Delayed.return
        (report ~bound_missing:false (pieces_runs (pieces_extend ps n)))
    else if root_owned && starts_at_zero then
      Delayed.return
        (report ~bound_missing:false (pieces_runs (ps @ [ (hi, n, false) ])))
    else
      if%sat Expr.Infix.(hi < n) then
        Delayed.return
          (report ~bound_missing:false (pieces_runs (ps @ [ (hi, n, false) ])))
      else
        Delayed.return
          ~learned:[ Expr.Infix.(hi == n) ]
          (report ~bound_missing:false (pieces_runs ps))

  (** [free]'s test ([ShapedStack.v] [covered], [ShapedTree.v] [tree_covers]):
      the bound is held and either the root is owned over exactly [\[0, bound)],
      or there is no tree and the bound is 0. When it fails, what is missing:
      the bound if not held, and the gaps. *)
  let covered t : (unit, Sigs.free_report) result Delayed.t =
    match (t.bound, t.root) with
    | None, None -> Delayed.return (report ~bound_missing:true [])
    | None, Some tr ->
        let+ lead, _ = lead_piece tr in
        report ~bound_missing:true
          (pieces_runs (pieces_strip (lead @ tree_pieces tr [])))
    | Some extent, None ->
        let n = C.upper extent in
        if%sat Expr.Infix.(n == Expr.zero_i) then Delayed.return (Ok ())
        else Delayed.return (report ~bound_missing:false [ (Expr.zero_i, n) ])
    | Some extent, Some tr ->
        let n = C.upper extent in
        let lo, hi = tr.span in
        if towned tr.node then
          if%sat Expr.Infix.(lo == Expr.zero_i && hi == n) then
            Delayed.return (Ok ())
          else gaps_under tr n ~root_owned:true
        else gaps_under tr n ~root_owned:false

  let is_exclusively_owned t _ =
    let+ r = covered t in
    Result.is_ok r

  (** {1 Composition} *)

  (** The maximal owned subtrees, left to right. *)
  let rec owned_subtrees (t : tree) =
    match t.node with
    | NotOwned Totally -> []
    | NotOwned Partially -> (
        match t.children with
        | Some (l, r) -> owned_subtrees l @ owned_subtrees r
        | None -> [])
    | Owned _ -> [ t ]

  (** The other state's owned subtrees grafted in as produce grafts a node
      (Gillian-C's [merge], SHeapTree.ml:1509, in shape), then its bound
      produced; two owned windows that overlap, or two bounds, do not compose
      ([CanonicalTree.v] [vdisjoint]). Where a resource is not exclusive, two
      owned windows still do not compose, the first state's bound is kept, and
      nothing is learned of the windows, as Gillian-C's [merge] does. *)
  let compose s1 s2 : t Delayed.t =
    let subs =
      match s2.root with
      | None -> []
      | Some r -> owned_subtrees r
    in
    (* A tree kept though it owns nothing gives way to the other state's. *)
    let s1 =
      match s1.root with
      | Some r when is_unit r.node && not (List.is_empty subs) ->
          { s1 with root = None }
      | _ -> s1
    in
    let* s =
      List.fold_left
        (fun acc sub ->
          let* acc = acc in
          let learned =
            if C.exclusive then learned_in_bound acc sub.span else []
          in
          graft ~exclusive:true ~learned acc sub)
        (Delayed.return s1) subs
    in
    match (s.bound, s2.bound) with
    | _, None -> Delayed.return s
    | Some _, Some _ when not C.exclusive -> Delayed.return s
    | _, (Some _ as extent) -> set_bound s extent

  (** {1 Export} *)

  let rec owned_leaves (t : tree) acc =
    match (t.node, t.children) with
    | Owned n, Some _ when C.describes n -> (n, t.span) :: acc
    | _, Some (l, r) -> owned_leaves l (owned_leaves r acc)
    | Owned n, None -> (n, t.span) :: acc
    | NotOwned _, None -> acc

  (** The bound as [bounds], and every owned leaf as the node layer exports it,
      each resource's start put first in its ins. Leaves, not branches, unless
      [C.describes] the branch's node: a leaf's node always has cells, a
      branch's may be a summary. *)
  let assertions t =
    let bound =
      match t.bound with
      | None -> []
      | Some n -> [ (Bounds_pred, [], [ C.extent_out n ]) ]
    in
    let leaves =
      match t.root with
      | None -> []
      | Some r -> owned_leaves r []
    in
    bound
    @ List.concat_map
        (fun (n, (lo, hi)) ->
          List.map
            (fun (start, p, ins, outs) -> (Node_pred p, start :: ins, outs))
            (N.assertions n ~lo ~hi))
        leaves

  let assertions_others t =
    match t.root with
    | None -> []
    | Some r ->
        List.concat_map
          (fun (n, (lo, hi)) -> N.assertions_others n ~lo ~hi)
          (owned_leaves r [])

  (** {1 Fixes} *)

  let can_fix = function
    | Missing_cells _
    | Missing_window _
    | Missing_resource _
    | Valid_pointer_no_bound -> true
    | _ -> false

  let bounds_fixes () =
    List.map
      (fun (n, types) ->
        [ Fix.core_pred Bounds_pred [] [ n ]; Fix.types types ])
      (C.extent_fixes ())

  let node_fixes =
    Fix.map_corepred (fun (p, ins, outs) -> (Node_pred p, ins, outs))

  let cells_fixes ~lo ~hi = node_fixes (C.window_fixes ~lo ~hi)

  (** A move's window that missed lacks its cells ([BiAbductionFixes.v]
      [move_miss_fixes]). *)
  let window_fixes e ~lo ~hi =
    match classify e with
    | Miss -> cells_fixes ~lo ~hi
    | Error | Abort -> []

  let absent_window_fixes ~lo ~hi = cells_fixes ~lo ~hi

  (** A block of the given size holding zeros: the bound, then zeros over
      [\[0, size)] unless the size is zero. *)
  let alloc_zeroed ~size =
    let* blk = produce Bounds_pred (empty ()) [ size ] in
    if%sat Expr.Infix.(size == Expr.zero_i) then Delayed.return blk
    else produce (Node_pred Zeros) blk [ Expr.zero_i; size ]

  (** {1 Free} *)

  type lack = Sigs.free_report [@@deriving show, yojson]

  (** [free]'s test ([FreeOverride.v] [Bare_Block]): the tree refuses nothing,
      frees a block it covers ([covered]), and otherwise lacks the bound if it
      is not held and the gaps. *)
  let free_test t : (err_t, lack) Sigs.free_answer Delayed.t =
    let+ c = covered t in
    match c with
    | Ok () -> Sigs.Frees
    | Error report -> Sigs.Lacks report

  (** [free] of the window [\[lo, hi)] where the nodes carry a permission
      (Gillian-C's [free], SHeapTree.ml:1235-1257): the window is surely the
      whole block, and every byte of it is held and may be freed. *)
  let free_window (p : (N.t, C.extent) Sigs.permissions) ~lo ~hi t :
      (err_t, lack) Sigs.free_answer Delayed.t =
    let lacks ~bound_missing gaps =
      Delayed.return (Sigs.Lacks { Sigs.bound_missing; gaps })
    in
    match (t.bound, t.root) with
    | None, _ -> lacks ~bound_missing:true []
    | Some n, root ->
        if%ent p.whole n ~lo ~hi then
          match root with
          | None -> lacks ~bound_missing:false [ (lo, hi) ]
          | Some root -> (
              let+ r = frame_range ~rp:(Merge remove_node) root (lo, hi) in
              match r with
              | Error d -> Sigs.Refuses (Abort d)
              | Ok ({ node = NotOwned _; _ }, _) ->
                  Sigs.Lacks { Sigs.bound_missing = false; gaps = [ (lo, hi) ] }
              | Ok ({ node = Owned node; _ }, _) ->
                  if p.freeable node then Sigs.Frees
                  else Sigs.Refuses (Abort "free: the permission is too low"))
        else
          Delayed.return
            (Sigs.Refuses (Abort "free: the window is not the whole block"))

  (** [Sigs.FREE_BLOCK]: a freed block is valid nowhere and has no permission.
  *)
  let free_with args =
    match (C.permissions, args) with
    | None, [] -> Some free_test
    | Some p, [ lo; hi ] -> Some (free_window p ~lo ~hi)
    | _ -> None

  let freed_answer = function
    | Valid_pointer _ -> Some Expr.false_
    | Current_permission -> Some (Expr.string "None")
    | Load_action | Store_action | Drop_permission -> None

  let exclusive = C.exclusive

  (** [BiAbductionFixes.v] [read_free] and [gaps_fixes]: the bound if missing,
      and each gap as undefined bytes or a byte array, one alternative for every
      choice. *)
  let lack_fixes ({ bound_missing; gaps } : lack) =
    let wholes = if bound_missing then bounds_fixes () else [ [] ] in
    let rec choices = function
      | [] -> [ [] ]
      | (lo, hi) :: rest ->
          let tails = choices rest in
          List.concat_map
            (fun f -> List.map (fun t -> f @ t) tails)
            (cells_fixes ~lo ~hi)
    in
    List.concat_map
      (fun whole -> List.map (fun g -> whole @ g) (choices gaps))
      wholes

  (** The resources that repair a miss, one alternative per list
      ([C.access_fixes], [C.window_fixes], [C.extent_fixes]). *)
  let get_fixes : err_t -> pred Fix.t list = function
    | Missing_cells { access; ofs; chunk; _ } ->
        let access =
          match access with
          | Load -> `Load
          | Store -> `Store
        in
        node_fixes (C.access_fixes access ~ofs chunk)
    | Missing_window { lo; hi } -> cells_fixes ~lo ~hi
    | Valid_pointer_no_bound -> bounds_fixes ()
    | Missing_resource _ -> []
    | _ -> []

  let get_recovery_tactic _ _ = Recovery_tactic.none

  (** {1 Variables, substitution} *)

  let rec fold_tree f (t : tree) acc =
    let acc = f t acc in
    match t.children with
    | None -> acc
    | Some (l, r) -> fold_tree f r (fold_tree f l acc)

  let lvars { bound; root } =
    let b = Option.fold ~none:SS.empty ~some:C.extent_lvars bound in
    match root with
    | None -> b
    | Some r ->
        fold_tree
          (fun t acc ->
            let acc = SS.union acc (Range.lvars t.span) in
            match t.node with
            | Owned n -> SS.union acc (N.lvars n)
            | _ -> acc)
          r b

  let alocs { bound; root } =
    let b = Option.fold ~none:SS.empty ~some:C.extent_alocs bound in
    match root with
    | None -> b
    | Some r ->
        fold_tree
          (fun t acc ->
            let acc = SS.union acc (Range.alocs t.span) in
            match t.node with
            | Owned n -> SS.union acc (N.alocs n)
            | _ -> acc)
          r b

  let is_concrete { bound; root } =
    Option.fold ~none:true ~some:C.extent_is_concrete bound
    &&
    match root with
    | None -> true
    | Some r ->
        fold_tree
          (fun t acc ->
            acc && Range.is_concrete t.span
            &&
            match t.node with
            | Owned n -> N.is_concrete n
            | _ -> true)
          r true

  let substitution subst s =
    let le_subst = Subst.subst_in_expr subst ~partial:true in
    let rec on_tree (t : tree) =
      let lo, hi = t.span in
      {
        node =
          (match t.node with
          | Owned n -> Owned (N.substitution ~le_subst n)
          | n -> n);
        span = (le_subst lo, le_subst hi);
        children = Option.map (fun (l, r) -> (on_tree l, on_tree r)) t.children;
      }
    in
    Delayed.return
      {
        bound = Option.map (C.extent_substitution ~le_subst) s.bound;
        root = Option.map on_tree s.root;
      }
end

(** The block with CSE's choices and its types shown. *)
module Make_unsealed (N : Sigs.NODE) = struct
  module Block = Make_block (N) (Cse_choices (N))
  include Block

  (* The deriver prints a constructor under the path written in the type's
     equation, so this path is the one errors are printed with. *)
  module BlockTree = struct
    module Make_unsealed = Block
  end

  type access = BlockTree.Make_unsealed.access = Load | Store
  [@@deriving show, yojson]

  type miss_reason = BlockTree.Make_unsealed.miss_reason = Size | Cell
  [@@deriving show, yojson]

  type err_t = BlockTree.Make_unsealed.err_t =
    | Missing_cells of {
        reason : miss_reason;
        access : access;
        ofs : Expr.t;
        chunk : Chunk.t;
      }
    | Missing_window of { lo : Expr.t; hi : Expr.t }
    | Out_of_bounds of { lo : Expr.t; hi : Expr.t }
    | Missing_resource of { pred : string; window : (Expr.t * Expr.t) option }
    | Misaligned of { ofs : Expr.t; chunk : Chunk.t }
    | Unknown_chunk of string
    | Ill_shaped_args of string
    | Valid_pointer_no_bound
    | Valid_pointer_args of Expr.t list
    | Abort of string
  [@@deriving show, yojson]
end

(** The block, which spans [\[0, bound)].

    Its actions are [validpointer] and [weakvalidpointer] with arguments
    [[ofs]], answering [[valid]]; [load] with [[chunk; ofs]], answering
    [[value]]; and [store] with [[chunk; ofs; value]]. Its predicates are the
    node resources with the window's start first in the ins ([single]:
    [[ofs; chunk]]; [array]: [[ofs; count; chunk]]; [hole] and [zeros]:
    [[lo; hi]]) and [bounds], with no ins and the size as its one out. *)
module Make (N : Sigs.NODE) :
  Sigs.STACK_BLOCK with type lack = Sigs.free_report =
  Make_unsealed (N)
