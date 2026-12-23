(** The CSE block-tree stack, assembled for this instance's front end.

    The memory is one of two stacks ([Stacks.Choice]), chosen for each run once
    the program is compiled: the full stack ([Stacks.CompCert]), and for
    bi-abduction of a program with no global variable the same stack without
    permission levels ([Stacks.CompCertNoGlobals]). Beside it, the global
    environment ([CGEnv]). Programs are compiled by the instance's parser and
    compiler and run against its runtime ([runtime/]), whose [malloc], [calloc]
    and [free] keep no size header, since a block holds its bound. *)

module Memory =
  Stacks.Choice.Make (Stacks.CompCert.Memory) (Stacks.CompCertNoGlobals.Memory)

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

  (* The stack is chosen from the program's symbols, before the engine makes
     the first state ([MyMonadicSMemory.Make]'s [init]). *)
  let init genv =
    CGEnv.set_init_data genv;
    Stacks.Choice.choose genv
end
