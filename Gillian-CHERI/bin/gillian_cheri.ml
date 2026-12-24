open Cheri_gil_lib

module Lifter =
  Gillian.Debugger.Lifter.Gil_lifter.Make (MonadicSMemory) (ParserAndCompiler)

module CLI =
  Gillian.Command_line.Make (Cse_memory.Global_env) (CMemory) (MonadicSMemory)
    (ParserAndCompiler)
    (Cse_memory.External.M)
    (Gillian.Bulk.Runner.DummyRunners)
    (Lifter)

let () = CLI.main ()
