(** The interfaces between the layers of the CSE block-tree stack.

    The stack is a port of the Rocq development in the CSE repository
    ([bot_theories/]): a block is a tree over a node layer, and the memory is
    built around the block from state combinators. Each layer is a functor over
    the interface of the layer below, as its Rocq counterpart is, so a layer
    compiles and is tested without the others. *)

open Gil_syntax
open Monadic
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS

(** Why an operation declined. A decline is CSE's abort: the model has no answer
    on this path. It is reported as an error that no fix repairs, and it never
    makes a path vanish. *)
type decline = string [@@deriving show, yojson]

(** The resources of a node. Each describes one window [\[lo, hi)] of a block.
    Their ins and outs here leave out the window's start [lo], which the tree
    passes separately:

    - [Single]: ins [[chunk]], outs [[value]];
    - [Array]: ins [[count; chunk]], or [[count; chunk; class]] where every
      element is in one class, outs [[values]], a GIL list. The classes are
      [{{ "int" }}], an integer in the chunk's range, and [{{ "ptr" }}], a
      fragment of a pointer;
    - [Part]: ins [[chunk; from; upto]], outs [[value]]: bytes [\[from, upto)]
      of what a store of the value at the chunk builds, the window starting at
      byte [from]; or [[chunk; from; upto; {{ "elem" }}]], where the out is an
      element of any kind as an array's list holds it. [from] and [upto] are
      literals;
    - [Hole]: ins [[hi]], no outs: undefined memory up to [hi];
    - [Zeros]: ins [[hi]], no outs.

    A resource over an empty window is false, not emp. *)
type node_pred = Single | Array | Part | Hole | Zeros
[@@deriving show, yojson]

(** What an owned tree node holds: CSE's [Owned_Node] at the CompCert
    configuration. Values cross this interface as Gillian-C's GIL values
    ([{{ "int", n }}], [{{ "long", n }}], [{{ loc, ofs }}], [undefined]).
    Offsets and widths are GIL integers, in bytes. *)
module type NODE = sig
  type t [@@deriving yojson]

  val pp : Format.formatter -> t -> unit

  (** The chunk a name stands for, of those the node knows ([OwnedNode.v]
      [chunk_of_string]). *)
  val chunk_of_string : string -> Chunk.t option

  (** Whether an access at this offset is aligned for this chunk
      ([Alignment_Config]). *)
  val aligned : Expr.t -> Chunk.t -> Expr.t

  (** The content of a fresh block of the given size: undefined. *)
  val init : size:Expr.t -> t

  (** Whether a parent holding this content drops its children: all zeros or all
      undefined, decided on the node's form with no solver call. *)
  val folds : t -> bool

  (** The two parts of a node over [\[lo, hi)] cut at [at], with [lo < at < hi].
  *)
  val split : t -> lo:Expr.t -> hi:Expr.t -> at:Expr.t -> (t * t, decline) DR.t

  (** The node of two adjacent nodes, over [\[lo, mid)] and [\[mid, hi)]. *)
  val merge :
    left:t -> lo:Expr.t -> mid:Expr.t -> right:t -> hi:Expr.t -> t Delayed.t

  (** The node a store of this value at this chunk builds. *)
  val store : chunk:Chunk.t -> Expr.t -> (t, decline) DR.t

  (** The value a load at this chunk reads off a node spanning exactly the
      load's window [\[lo, hi)]. *)
  val load :
    t -> lo:Expr.t -> hi:Expr.t -> chunk:Chunk.t -> (Expr.t, decline) DR.t

  (** Where a resource starting at [lo] ends, from its ins alone. [None] when
      the ins are ill-formed. *)
  val rm_hi : node_pred -> lo:Expr.t -> ins:Expr.t list -> Expr.t option

  (** The node a resource describes and where it ends. Learns what the resource
      assumes; vanishes where it is false; raises where its ins and outs do not
      have the resource's shape. *)
  val produce :
    node_pred ->
    lo:Expr.t ->
    ins:Expr.t list ->
    outs:Expr.t list ->
    (t * Expr.t) Delayed.t

  (** The outs of a resource read off a node spanning exactly [\[lo, hi)]. *)
  val consume :
    node_pred ->
    t ->
    lo:Expr.t ->
    hi:Expr.t ->
    ins:Expr.t list ->
    (Expr.t list, decline) DR.t

  (** The resources a leaf over [\[lo, hi)] is, as (start, resource, ins, outs)
      with the ins leaving out the start, and the pure facts that go with them.
      A leaf may be several resources: a cut through one array element keeps the
      values beside the cut at their chunk and a part of the cut value beside
      them, which no one resource describes. *)
  val assertions :
    t ->
    lo:Expr.t ->
    hi:Expr.t ->
    (Expr.t * node_pred * Expr.t list * Expr.t list) list

  val assertions_others : t -> lo:Expr.t -> hi:Expr.t -> Asrt.atom list
  val lvars : t -> SS.t
  val alocs : t -> SS.t
  val substitution : le_subst:(Expr.t -> Expr.t) -> t -> t
  val is_concrete : t -> bool
end

(** What [free] lacks when it misses: whether the bound is held, and the runs of
    addresses under it that hold no cell, lowest first. *)
type free_report = { bound_missing : bool; gaps : (Expr.t * Expr.t) list }
[@@deriving show, yojson]

(** How a failure is classified, as CSE's outcomes are: a miss lacks a resource
    and can be fixed by producing it; an error is the program's fault; an abort
    is the model declining. *)
type failure = Miss | Error | Abort [@@deriving show, yojson]

(** What [free] finds in a block ([FreeOverride.v] [Free_Block]). *)
type ('err, 'lack) free_answer =
  | Frees  (** nothing refuses, and the block is wholly held *)
  | Refuses of 'err  (** an error ([Free_Block.refuse]) *)
  | Lacks of 'lack
      (** a miss, reporting what the block lacks ([Free_Block.lack_outs]) *)

(** A block the stacks are built on ([StackBlock.v] [Stack_Block]): a memory
    model, the move's windows ([Move_Entry]), which of its actions is a validity
    query ([Valid_Entry]), and what it decides of [free] ([Free_Block]). A block
    tree is one ([BlockTree]); the permission level over any [STACK_BLOCK] is
    another ([PermLayer]), so the stack with the level and the stack without it
    are one assembly over the two ([Stacks.CC_Stack]). Beside these, the
    allocations and the fixes bi-abduction asks of a block. *)
module type STACK_BLOCK = sig
  include Gillian.Combinators.MyMonadicSMemory.S

  val classify : err_t -> failure

  (** A fresh block of the given size: the tree's is the bound and one undefined
      leaf, or the bound alone when the size is zero, and the level's holds it
      at [Freeable] ([PermissionLayer.v] [cmm_init]). Branches on which. *)
  val alloc : size:Expr.t -> t Delayed.t

  (** A fresh block of the given size holding zeros, as Gillian-C's [prod_zeros]
      initialises a global: the bound, then zeros over [\[0, size)] unless the
      size is zero. *)
  val alloc_zeroed : size:Expr.t -> t Delayed.t

  (** Whether an action is a validity query ([validpointer],
      [weakvalidpointer]): on a freed block the stack answers it [false]
      ([ValidEntry.v]). *)
  val is_valid_pointer : action -> bool

  (** What a block that [free] misses lacks ([Free_Block.lack_outs]). *)
  type lack [@@deriving show, yojson]

  (** [free]'s test of a live block. *)
  val free_test : t -> (err_t, lack) free_answer Delayed.t

  (** What provides a lack: one alternative per fix. *)
  val lack_fixes : lack -> pred Gillian.Combinators.Fix.t list

  (** A window of a block as the move carries it. *)
  type subtree

  (** The move's source window [\[lo, hi)] ([MoveEntry.v] [Move_Entry.load]). *)
  val load_subtree : t -> lo:Expr.t -> hi:Expr.t -> (subtree, err_t) DR.t

  (** The move's destination window, of the subtree's width, starting at [lo]
      ([MoveEntry.v] [Move_Entry.store]). *)
  val store_subtree : t -> lo:Expr.t -> subtree -> (t, err_t) DR.t

  (** The window of [size] zero bytes, of which there is at least one
      ([ZeroEntry.v] [Zero_Payload]): what the store of zeros writes in the
      place of the window of a move. *)
  val zeros_subtree : size:Expr.t -> subtree Delayed.t

  (** A window with a value that the caller of a move gives for the block: the
      block keeps the value with the window and reads it in [store_subtree], and
      nothing in between looks at it. [None] where the block reads no such
      value: a move that gives one is ill-shaped.

      The value is no input of a program's move, which has the two windows and
      the size alone. The layer that authorises a move chooses it at each call,
      from the permissions of the two capabilities ([CheriAuthorise.v]
      [cmove_tags]). It is a value, and not an application of the stack for each
      choice as in the Rocq, because each application of [CseMemory.Make] has a
      state of its own type, and the moves of a program run on one memory. *)
  val mark_subtree : Expr.t -> (subtree -> subtree) option

  (** The fixes of a move's window operation that missed. *)
  val window_fixes :
    err_t -> lo:Expr.t -> hi:Expr.t -> pred Gillian.Combinators.Fix.t list

  (** The fixes of a move's window [\[lo, hi)] on a block the map does not hold
      ([BiAbductionFixes.v] [move_miss_fixes]). *)
  val absent_window_fixes :
    lo:Expr.t -> hi:Expr.t -> pred Gillian.Combinators.Fix.t list

  (** The fixes of a bound that is not held. *)
  val bounds_fixes : unit -> pred Gillian.Combinators.Fix.t list
end

(** A block with what the freeable entry ([FreeOverride]) asks of it beside
    [STACK_BLOCK]. [FreeOverride.Cse] gives CSE's answers over any
    [STACK_BLOCK]. *)
module type FREE_BLOCK = sig
  include STACK_BLOCK

  (** [free]'s test of a live block, given [free]'s arguments besides the
      block's location; [None] where [free] does not take these arguments. *)
  val free_with :
    Expr.t list -> (t -> (err_t, lack) free_answer Delayed.t) option

  (** What a freed block answers to an action that is a query, and [None] for an
      action that is not one. *)
  val freed_answer : action -> Expr.t option

  (** Whether producing [freed] on a live block is false. Where it is not, it
      replaces the block. *)
  val exclusive : bool
end

(** What an operation does at a window that it finds not wholly held. *)
type use = Reading | Writing | Taking of node_pred

(** What is there of such a window: the block holds nothing at all; it holds no
    tree; the tree owns none of the window; the tree owns a part of it. *)
type held = No_block | No_tree | None_of_it | Part_of_it

(** What a block decides from its nodes, where a node carries a permission. A
    permission is given by its name. *)
type ('node, 'extent) permissions = {
  exact : 'node -> string option;
      (** the permission of every byte of the node, where they all have one *)
  writable : 'node -> bool;
  inherit_from : old:'node -> 'node -> 'node;
      (** the node a store writes, with the permission of the one it replaces *)
  freeable : 'node -> bool;
  outside : 'extent -> Expr.t -> Expr.t;
      (** an offset at which no pointer is weakly valid, whatever is held *)
  whole : 'extent -> lo:Expr.t -> hi:Expr.t -> Expr.t;
      (** [\[lo, hi)] is the whole block *)
  drop : string -> 'node -> 'node;
      (** the node with this permission on every byte *)
  rejoin : 'node -> left:'node -> right:'node -> 'node;
      (** a parent's node, its content kept, with the permissions that its two
          children's give *)
}

(** What a block over a tree decides, beside what its nodes do ([BlockTree]).
    [BlockTree.Cse_choices] is CSE's. *)
module type BLOCK_CHOICES = sig
  type node

  (** {1 The bound} *)

  (** Where a block starts and ends *)
  type extent [@@deriving yojson]

  val pp_extent : Format.formatter -> extent -> unit

  (** The extent of a block of this size *)
  val extent_of_size : Expr.t -> extent

  (** The end of the block *)
  val upper : extent -> Expr.t

  (** The test an access and a produce under a bound make of their window *)
  val within : extent -> lo:Expr.t -> hi:Expr.t -> Expr.t

  (** The arguments of the resource [bounds]: an extent, or the statement that
      there is none. [None] where they do not have the resource's shape. *)
  val extent_of_args : Expr.t list -> extent option Delayed.t option

  (** The out of [bounds] *)
  val extent_out : extent -> Expr.t

  (** The out of [bounds] on a block that holds cells and no bound; [None] where
      consuming it then misses *)
  val absent_extent_out : Expr.t option

  (** Of an allocation that does not branch: the arguments' extent and the
      window it allocates. [None] where they are ill-shaped. *)
  val instantiate : Expr.t list -> (extent * (Expr.t * Expr.t)) option

  val extent_lvars : extent -> SS.t
  val extent_alocs : extent -> SS.t
  val extent_is_concrete : extent -> bool
  val extent_substitution : le_subst:(Expr.t -> Expr.t) -> extent -> extent

  (** {1 The resources} *)

  (** Whether a resource produced over a held one is false. Where it is not, it
      replaces what is held. *)
  val exclusive : bool

  (** Whether a tree that owns nothing stays, with its span, until a resource is
      produced into it *)
  val keep_unowned_tree : bool

  (** Whether the layers above have decided that a window is not empty. Where
      they have not, the block tests it, and an empty window is false. *)
  val windows_not_empty : bool

  (** Whether a consume tests its window against the bound and grows the tree to
      it, as an access does. Where it does not, a window outside the tree
      misses. *)
  val consume_as_access : bool

  (** How many of a node resource's [given] arguments after its start are ins *)
  val n_ins : node_pred -> given:int -> int

  (** Whether a branch's node describes its whole window, so that the branch is
      exported as one resource and not by its leaves *)
  val describes : node -> bool

  (** [None] where the nodes carry no permission: a store writes any node, a
      validity query is answered from the bound, and [free] frees a block that
      is wholly held *)
  val permissions : (node, extent) permissions option

  (** {1 The fixes of bi-abduction}

      As the block's resources, a fix's leave out the location and have the
      window's start as the first of their ins. *)

  (** Whose fixes repair a window that is not wholly held: a load's, a store's,
      or none. What is [Taking] a resource is fixed at the resource's chunk. *)
  val fixed_as : use -> held -> [ `Load | `Store ] option

  (** The fixes of an access at an offset and a chunk *)
  val access_fixes :
    [ `Load | `Store ] ->
    ofs:Expr.t ->
    Chunk.t ->
    node_pred Gillian.Combinators.Fix.t list

  (** The fixes of a window [\[lo, hi)] that a move or [free] lacks *)
  val window_fixes :
    lo:Expr.t -> hi:Expr.t -> node_pred Gillian.Combinators.Fix.t list

  (** The fixes of a bound that is not held, each the out of [bounds] and the
      types of its fresh variables *)
  val extent_fixes : unit -> (Expr.t * (Expr.t * Type.t) list) list
end
