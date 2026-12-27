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

  (** The bound, fresh. *)
  val bounds_fix : unit -> pred Gillian.Combinators.Fix.t
end
