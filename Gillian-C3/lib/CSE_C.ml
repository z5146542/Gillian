(** The CSE block-tree stack, assembled for this instance's front end.

    From the bottom: CSE's node layer and block ([Node], [BlockTree]), the
    block's permission ([PermLayer]), the freeable entry ([FreeOverride]), and
    the map with the move, allocation and the pointer boundary ([CseMemory]).
    Beside it, the global environment ([CGEnv]). Programs are compiled by the
    instance's parser and compiler and run against its runtime ([runtime/]),
    whose [malloc], [calloc] and [free] keep no size header, since a block holds
    its bound. *)

module Block = Cse_states.BlockTree.Make (Cse_states.Node)
module PermBlock = Cse_states.PermLayer.Make (Block)
module Entry = Cse_states.FreeOverride.Make (PermBlock)

module Genv = struct
  let genv () = !CGEnv.init_data
end

module Memory = Cse_states.CseMemory.Make (Genv) (Entry)

module MonadicSMemory_Base = struct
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

module ParserAndCompiler = CParserAndCompiler
module ExternalSemantics = External.M
module InitData = Global_env

module MyInitData = struct
  type t = InitData.t [@@deriving yojson]

  let init = CGEnv.set_init_data
end
