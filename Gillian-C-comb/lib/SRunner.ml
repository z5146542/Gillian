(** [bulk-wpst] on this instance's memory. Gillian-C's runner
    ([Gillian-C/lib/SRunner.ml]) names its own memory; the suite, which says
    what the tests are and what is reset before each, is Gillian-C's. *)

open Gillian

module Outcome =
  Bulk.Outcome.Make_Symbolic (MonadicSMemory) (Cgil_lib.CParserAndCompiler)
    (General.External.Dummy (Gil_syntax.Annot.Basic))

module Suite = Cgil_lib.SRunner.Suite

module Expectations = struct
  type matcher = Bulk.Checkers.Make(Outcome).matcher
  type outcome = Outcome.t
  type category = Suite.category
  type info = Suite.info

  let expectation (expect : matcher) _ outcome =
    expect.finish_in_normal_mode AllOfThem outcome
end

include Bulk.Runner.Make (Outcome) (Suite) (Expectations)
