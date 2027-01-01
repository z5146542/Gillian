(** Gillian-C's memory assembled from the port's combinators.

    From the bottom: Gillian-C's node ([GC_Node]); the port's tree and block
    with Gillian-C's choices ([BlockTree.Make_block], [GC_Choices]); the empty
    block's miss ([MissAtZero]); the freeable entry ([FreeOverride]); the map
    with the move and the allocation ([CseMemory]); the product with the global
    environment. This is [Stacks.CC_Stack] without the set of defined lists, and
    without the permission level, since a node carries its permission. *)

open Gil_syntax
open Monadic
open Cse_memory
open Cse_memory.Cse_states
module Block = BlockTree.Make_block (GC_Node) (GC_Choices)
module Zero = MissAtZero.Make (Block)
module Entry = FreeOverride.Make (Zero)

(** An offset and a value are used as they are. A location is looked up by the
    path's equalities alone: for an action or a consume before the map is
    reached ([MonadicSMemory]), and for a produce by the map, which takes a
    fresh location where the lookup fails, as Gillian-C does. *)
module Boundary : CseMemory.BOUNDARY = struct
  let wrap ofs = Delayed.return ofs
  let norm_val v = Delayed.return v
  let resolve_location ~keys:_ loc = Delayed.return loc
  let resolve_pointer ~keys:_ v = Delayed.return v

  let allocation = function
    | [ _low; _high ] as args -> Some (CseMemory.Instantiate args)
    | _ -> None

  (* [Gillian-C/lib/MonadicSMemory.ml] 276-279, [SHeapTree.ml] 1454-1455 *)
  let move_finds_both = true

  (* [SHeapTree.ml] 1389-1401 *)
  let nonempty_args =
    [
      Expr.zero_i;
      Expr.one_i;
      Expr.string
        (Cgil_lib.ValueTranslation.string_of_permission Cgil_lib.Perm.Nonempty);
    ]

  (* What no resource repairs is reported as a bug
     ([Gillian-C/lib/MonadicSMemory.ml] 860-865). *)
  let aborts_vanish = false
  let offset_facts _ = []
end

module Memory =
  CseMemory.Make_with (Gillian.Combinators.PMap.ALocImpl) (Boundary)
    (Stacks.CC_Stack.Genv)
    (Entry)

module Stack = struct
  include
    Gillian.Combinators.Product.Make
      (struct
        let id1 = "mem_"
        let id2 = "genv_"
      end)
      (Memory)
      (CGEnv.M)

  let pp f (s1, _) = Memory.pp f s1
end

(** Gillian-C's global environment, given to the port's [CGEnv]: the two are the
    same definitions in two libraries. *)
module Init_data = struct
  module Gc = Cgil_lib.Global_env

  type t = Gc.t [@@deriving yojson]

  let convert (genv : t) : Global_env.t =
    Cgil_lib.String_map.fold
      (fun loc def acc ->
        match def with
        | Gc.FunDef f -> Global_env.add_fundef acc loc f
        | Gc.GlobVar v -> Global_env.add_globvar acc loc v)
      genv Global_env.empty

  let init genv =
    CGEnv.allocated_functions := !Cgil_lib.Config.allocated_functions;
    CGEnv.set_init_data (convert genv)

  (** Whether the program has a function or a global at this location. *)
  let defines loc = Option.is_some (Global_env.find_def !CGEnv.init_data loc)
end
