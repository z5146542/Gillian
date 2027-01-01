(** Gillian-C with its symbolic memory replaced by [Gc_comb_lib.MonadicSMemory]:
    everything else is [gillian-c]'s ([Gillian-C/bin/gillian_c.ml]), but for the
    debugger's view of the heap. *)

open Cgil_lib
module SMemory = Gc_comb_lib.MonadicSMemory

module CLI =
  Gillian.Command_line.Make (Global_env) (CMemory) (SMemory)
    (CParserAndCompiler)
    (External.M)
    (struct
      let runners : Gillian.Bulk.Runner.t list =
        [ (module CRunner); (module Gc_comb_lib.SRunner) ]
    end)
    (Gillian.Debugger.Lifter.Gil_lifter.Make (SMemory) (CParserAndCompiler))

let () = CLI.main ()
