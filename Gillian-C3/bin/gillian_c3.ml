module C3 = C3gil_lib
module Base = C3.Lib.CSE_C_Base

module Lifter =
  Gillian.Debugger.Lifter.Gil_lifter.Make
    (C3.MonadicSMemory)
    (Base.ParserAndCompiler)

module CLI =
  Gillian.Command_line.Make
    (Base.InitData)
    (Gillian.Combinators.Cmemory.Make (Base.InitData))
    (C3.MonadicSMemory)
    (Base.ParserAndCompiler)
    (Base.ExternalSemantics)
    (struct
      let runners : Gillian.Bulk.Runner.t list = [ (module C3.SRunner) ]
    end)
    (Lifter)

let () = CLI.main ()
