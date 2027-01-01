# Gillian-C-comb: Gillian-C's memory, assembled from the CSE combinators

An instance for one comparison. `Gillian-C3` differs from `Gillian-C` in two ways at once: how
its symbolic memory is built (a stack of combinators, `cse-memory/`, where Gillian-C has one
hand-written tree) and what that memory decides (bounded integers, alignment, an offset's wrap,
a block-level permission, undefined array elements, CSE's fixes). This instance separates the
two. Its memory is built as Gillian-C3's is and decides as Gillian-C's does, so its cost beside
Gillian-C is the cost of the construction, and Gillian-C3's cost beside it is the cost of what
Gillian-C3 decides.

It is not a verifier to rely on. It reproduces Gillian-C's answers, the unsound ones included
("What it copies", below).

## What it is made of

- **The front end is Gillian-C's, unmodified**, as the library `gillian-c.cgil_lib`: the parser
  and compiler, the annotation logic, the runtime, the external semantics, the global
  environment and the concrete memory. The program, the GIL it compiles to, and the names and
  arguments of the actions and core predicates are Gillian-C's. The binary
  (`bin/gillian_c_comb.ml`) is `gillian-c`'s with the symbolic memory replaced.
- **The memory is the port's stack** (`lib/Comb_C.ml`), from the bottom:

  | layer | from | |
  |---|---|---|
  | the node | `lib/GC_Node.ml` | Gillian-C's content and its permission, as `SHeapTree.ml`'s `Node` decides them, written as a `Sigs.NODE` |
  | the tree and the block | `cse-memory`, `BlockTree.Make_block` | the port's, given Gillian-C's choices (`lib/GC_Choices.ml`, a `Sigs.BLOCK_CHOICES`) |
  | the empty block's miss | `cse-memory`, `MissAtZero` | the port's |
  | the freeable entry | `cse-memory`, `FreeOverride` | the port's |
  | the map, the move, allocation | `cse-memory`, `CseMemory.Make_with` | the port's, given Gillian-C's boundary (`Comb_C.Boundary`, a `CseMemory.BOUNDARY`) |
  | the global environment | `cse-memory`, `CGEnv`, by `Product` | the port's |

  Gillian-C3's stack has two more layers, the permission level (`PermLayer`) and the set of
  defined lists (`Defined`). Neither has a counterpart here: a node carries its permission, and
  an array's elements are defined values.
- **The glue** (`lib/MonadicSMemory.ml`) is what Gillian-C decides above its tree: an
  unresolved location, an empty window, the global initialiser's store of zeros, the cases of
  `genv_getdef`, and the fix for a location. `lib/SRunner.ml` is the bulk runner over this
  memory; Gillian-C's own names Gillian-C's memory.

The port's layers take what they decide as arguments, and `Gillian-C3` and `Gillian-CHERI`
pass CSE's (`BlockTree.Cse_choices`, `FreeOverride.Cse`, `CseMemory.Make`). Upstream's `t_c`
(`transformers/`) is a different construction: Gillian-C's tree taken whole, under upstream's
map and freeable combinators.

## The choices it takes from Gillian-C

| | Gillian-C, and this instance | Gillian-C3 |
|---|---|---|
| integers | unbounded in values, arithmetic, casts and memory | in the chunk's range, wrapping |
| alignment | not tested | tested, and stated by a points-to |
| an offset | used as it is | wrapped modulo 2^64 |
| permission | in each node, an out of every cell resource | one level per block |
| a block's bound | a pair `[low, high)`; `malloc`'s blocks start below 0, at their header | one size, the block is `[0, size)` |
| a resource produced over a held one | replaces it | is false |
| an empty window | emp | false |
| a tree that owns nothing | kept, with its span | dropped |
| a consume | tests the bound and may grow the tree, as an access | the window must lie in the tree |
| array elements | defined values, or the whole array undefined | any element may be undefined |
| a load at another chunk | Gillian-C's `Node.decode` | byte by byte |
| finding a block | the path's equalities, else an error (an action, a consume) or a fresh location (a produce) | then an entailment over the known locations |
| fixes, in bi-abduction | the cell with a fresh value at `Freeable`; a location's equality | CSE's fix table |
| a failure no resource repairs, in bi-abduction | a bug | an abort, which vanishes |

`Fast.ml`, the port's way of not asking the solver a question that a held fact answers, is
kept. It is how the layers ask and not something the memory decides, so this instance can ask
slightly fewer questions than Gillian-C for the same tests.

## What it copies

Whatever Gillian-C's memory answers, right or wrong. One case found while building it: in
`SHeapTree.ml`'s `Node.decode`, the guard of a load from an array at another chunk reads as
`(size c < size chunk) == all_zeros`, so a load at a chunk that is not wider than the array's
elements, from an array that is not zeros, reads 0. Gillian-C, and this instance, verify

    /*@ spec first(p) {
          requires: (p == #p) * ARRAY(#p, char, 4, #xs) * (len #xs == 4)
          ensures: ARRAY(#p, char, 4, #xs) * (ret == int(0))
        } */
    int first(signed char *p) { return p[0]; }

which is false: compiled, `first` returns 5 on bytes that are 5. The program is
`examples/decode_guard/signed.c`; `unsigned.c` beside it is the control, which fails on both
tools as it should, and `run.c` is the compiled run.

## Where it still differs from Gillian-C

The differences known. No run of the suites below shows any of them.

- The typing facts of an exported state come after its resources, as every combinator gives
  them; Gillian-C gives them beside each cell.
- Some spans are different terms for the same value, and one trivially true test of a
  three-way split is not asked.
- The facts an array's produce learns are added before its window is framed, not after.
- Consuming an array reduces its length before the bound test, not after.
- When two locations become equal, which of the two blocks is grafted onto the other is the
  port's choice; an owned window over a partly held one then makes the path vanish where
  Gillian-C overwrites; and merging with a freed block vanishes where Gillian-C raises.
- A bound produced as `null` on an absent location and then consumed misses; Gillian-C answers.
- `mem_setZeros` on a freed block ends the path; Gillian-C reports a use after free. The runtime
  calls it only on a global it has just made.

It has no view of the heap for the debugger.

## Building and running

    dune build ./Gillian-C-comb/bin/gillian_c_comb.exe
    dune exec -- Gillian-C-comb/bin/gillian_c_comb.exe verify <files> <Gillian-C's flags>

It takes Gillian-C's commands and flags, on Gillian-C's unedited examples. `verify`, `wpst`,
`bulk-wpst` and `act` are the ones tested.

## What was tested

Against `gillian-c` built from the same tree, on Gillian-C's own inputs:

| suite | outcome |
|---|---|
| `Gillian-C/examples/amazon`, the `default` target | 374 success, 0 failed, 4 vanished paths over 42 tests on both; no test differs |
| its `bugs` targets; three postconditions broken on purpose | the same marks per test; the broken ones fail |
| `Gillian-C/scripts/testVerif.sh`'s programs, and `bst.c` | 40 tests, none differs |
| `Gillian-C/scripts/testSymb.sh` | the same verdicts |
| Collections-C (`collections-c-for-gillian`, `gillian-compcert/normal`, CI's command) | 159 of 159 pass on both |
| `Gillian-C/examples/act`, six programs at `--bi-unroll` 1, 2, 3 | the same specifications per procedure, equal as printed text: 50, 82 and 108 |

And the port is as it was: `Gillian-C3`'s `testVerif.sh`, `testDefined.sh`, `testConcrete.sh`
and `testACT.sh` (also `--cuts` and `--full-stack`), the `cse-memory` tests and
`Gillian-CHERI/test` give the output they gave before its layers took arguments, and its
bi-abduction specifications at 1, 2 and 3 are equal as text.

## Measured

On 2027-01-01, one machine (12 cores), the three binaries built from one tree; each run alone,
three rounds with the binaries interleaved, at a load of 1.1 to 3.2. A time is the wall clock
of the whole command, the median of the three; a memory is the peak resident set, a GB being
10^6 KB. In the `act` rows the time is summed over the six programs, and the counts are success
and bug specifications. `gillian-c3` runs its own edited AWS suite (51 tests) and its own
versions of the six `act` programs; its AWS figure is one run.

| suite | `gillian-c` | this instance | `gillian-c3` |
|---|---|---|---|
| AWS, the whole suite | 257.3 s, 1.51 GB | 277.5 s, 1.54 GB | 549.9 s, 2.52 GB |
| Collections-C, 159 tests | 12.4 s, 159 pass | 13.2 s, 159 pass | 17.1 s, 158 pass |
| `act`, `--bi-unroll` 1 | 0.73 s, 35 and 15 | 0.74 s, 35 and 15 | 1.81 s, 29 and 43 |
| `act`, `--bi-unroll` 2 | 1.02 s, 65 and 17 | 1.00 s, 65 and 17 | 11.95 s, 90 and 88 |
| `act`, `--bi-unroll` 3 | 1.58 s, 86 and 22 | 1.58 s, 86 and 22 | 43.96 s, 220 and 219 |

- On the AWS suite this instance takes 1.08 times Gillian-C's time (1.09, 1.08 and 1.08 in the
  three rounds), where Gillian-C3 takes 2.14 times. Upstream's `t_c` takes 262.0 s, 1.02 times.
- In bi-abduction it takes Gillian-C's time. At `--bi-unroll` 3 it asks the solver 345
  questions, Gillian-C 357 and Gillian-C3 10,024 (one run each).
- `gillian-c3` built with the layers' arguments takes 547.1 s on its AWS suite, and the times
  of the table on the other two.

What the figures do not say:

- Where the 8% on the AWS suite is spent. It is not the solver, which answers in about 12 s
  for both.
- Which of Gillian-C3's choices costs what. Between this instance and Gillian-C3 the memory's
  choices, the front end's integers, the edited suite and the port's lookup of a block all
  change together.
- How much of Collections-C's time is compilation, which the three tools share.
