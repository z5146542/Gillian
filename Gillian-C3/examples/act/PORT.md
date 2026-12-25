# Bi-abduction on Gillian-C3

`gillian-c3 act` infers specifications by bi-abduction: it runs each procedure from no
precondition, answers each miss of the memory with a fix that the inferred precondition takes
on, and retries the action. This directory holds:
- Gillian-C's six `examples/act` programs, copied unedited;
- in `table/`, the bi-abduction example CSE works through (`g.c`), one program for each miss of
  CSE's fix table that C reaches from no precondition, `d2.c`, two fields of one structure read
  through the argument, and `link.c`, a pointer to the next structure stored, read back and
  compared with the one computed again;
- in `stacks/`, one program for each case of the stack `act` chooses (§"The stack `act` runs
  on").

The fixes are CSE's (`[BiAbductionInstance.v] [miss_fixes]`). Gillian-C's (`get_fixes`,
`Gillian-C/lib/MonadicSMemory.ml`) are the reference for structure.

The engine is this branch's, which differs from upstream's in two places.
- **Bi-abduction** (commit `406d8cc3`). An action's error is written from the state of the
  branch that raised it, and a fixed action is retried from the state of the branch that
  missed, as CSE's `BIE_nomiss` and `BIE_miss` do. `../../FINDINGS.md` §1.17 to §1.21 say what
  upstream's engine does instead, and the last table below sets the two side by side.
- **The matcher.** Each branch of a consume goes on with its own substitution
  (`../../FINDINGS.md` §1.26). No consume in `testACT.sh --all`'s runs has more than one
  successful branch, and every count below is the same with upstream's matcher.

The bi-abduction runtime compares pointers as Gillian-C's does but in one place: `==` between
two pointers answers whether they are the same block and offset, where Gillian-C's answers false
(`runtime/binops_archi64_bi_exec.gil`, `i__binop_cmplu_eq`; `../../FINDINGS.md` §2.27). The
programs here but `table/link.c` compare pointers only with `NULL`, so no count below depends on
it.

## Running it

    Gillian-C3/scripts/testACT.sh          # every program at --bi-unroll 1 and 2, but bst.c at 2
    Gillian-C3/scripts/testACT.sh --all    # and bst.c at 2 (about 3 s, 47 MB)

The script compares each procedure's numbers of tests, success specifications and bug
specifications, and the stack the run took, with `expected.txt`. With `--full-stack` it runs
every program on the full stack and compares with `expected-full.txt`; with `--cuts` it runs
with the three flags that cut cases and compares with `expected-cuts.txt` (§"Flags that cut
cases in bi-abduction"). `--all` combines with either; the two do not combine. A run that exits
non-zero, gives no result within its limit, or reports other counts or another stack fails. The
runs without `bst.c` at 2 take about 26 s.

`act`'s `--bi-unroll` bounds two things: how far a recursive call is run inline, and how many
times a path may fork. A path that forks past the bound is dropped with no specification
(`GillianCore/engine/general_semantics/general/g_interpreter.ml:2240`–`:2269`). At the
default of 1, every path stops at its first fork after the start.

## The stack `act` runs on

`act` runs a program whose symbol list has no variable on a stack without permission levels
(`cse-memory/lib/stacks/CompCertNoGlobals.ml`): the full stack with its permission level left out.
Both stacks are one assembly (`cse-memory/lib/stacks/CC_Stack.ml`) applied to the block below it:
the full stack's is the permission level (`cse-memory/lib/cse_states/PermLayer.ml`) over the block
tree, and the smaller stack's is the block tree itself. Any other program, and every other mode,
runs on the full stack (`cse-memory/lib/stacks/CompCert.ml`). A string literal is a variable, and a
function's block under `--allocated-functions` counts as one. `--full-stack` keeps the full
stack for every program. `Gillian-C3/lib/StackChoice.ml` makes the choice once the program is
compiled, and the run names it after the counts:

    STACK: CompCertNoGlobals, no permission level, as the program has no global variable
    STACK: CompCert, the program has global variables: calls

- **Why nothing is lost.** Only `dropperm` lowers a level, and only a global's initialisation
  calls it (`runtime/global_environment_common.gil`). So every block of a program with no
  global stays at `Freeable`, where each of the full stack's tests of the level passes. `act`
  is under-approximate, so leaving those tests out is a cut, as `--assume-level` is.
- **What the stack without levels leaves out.** The level's test at a load, a store, the move
  and `free`, its miss, and the fix that gives it. `free` still reports the bound and the gaps,
  and `valid_pointer` still answers on a freed block. What only a level answers is refused,
  with a message that names `--full-stack` (`FreeOverride.no_level`): a path that reaches
  `dropperm`, or consumes the `perm` predicate, ends there with no specification, and the
  other paths carry on; a specification that produces `perm` stops the run with the message
  (exit 125). For a path that ends, the message is not on the standard output but in the log,
  at the `normal` level, so a run writes it to `file.log` unless logging is disabled
  (`-l disabled`, as `testACT.sh` runs). A program with no global reaches none of them.
- **A block it holds nothing of.** The full stack misses the level of a block it holds nothing
  of before the block tests the access. Without levels, a load or store that the block would
  refuse there (an offset not aligned to its chunk, an unknown chunk, arguments of the wrong
  shape) misses too, and the fix is the block's bound; the load or store retried then meets the
  block's own test and its error, on one path. A load or store the block itself misses keeps
  the block's miss and its fixes, the window's cells. So a bug specification of a misaligned
  access holds the bound where the full stack's holds the permission:

      b_listConcat, x->next at an offset not a multiple of 8 (--bi-unroll 1)
        full stack           pre  x == (#l, #o) * <mem_perm>(#l; #q)
                             post (#o + 16) % 8 != 0 * 1 <= #q * <mem_perm>(#l; #q)
        without levels       pre  x == (#l, #o) * <mem_bounds>(#l; #n)
                             post (#o + 16) % 8 != 0 * <mem_bounds>(#l; #n)

- **What it gives.** The full stack's specifications less those of a level too low, which is
  what `--full-stack --assume-level` gives: the same counts per procedure, and the same
  specifications once the permission and a bound no fact names are read off. A callee's
  misaligned bug specification holds a resource of the block on both stacks, which the caller
  does not hold and cannot be given at a call (F7).
- **A freed block.** An access to a freed block runs on the empty block, as on the full stack
  (`cse-memory/lib/cse_states/FreeOverride.ml`), where a miss becomes the use after free. So every
  load and store at a freed block is a use after free on both stacks. At an offset that may be
  misaligned, the full stack misses the level first and reports it once; without levels the
  block's alignment test comes first, and the use after free is reported on each side of it
  (`stacks/frees.c`, `after_free_at`: 6 bug specifications at 2, against 4 with `--full-stack
  --assume-level`).
- **The tables below** are the full stack's, as `--full-stack` gives them, except where they
  say otherwise. `expected.txt` holds this stack's counts, and `expected-full.txt` the full
  stack's.

The six programs, each run alone, the median of three: success/bug, the time of the six
together and the largest peak memory among them, and the solver's queries. Run on 2026-12-25.

| configuration | 1 | 2 | 3 | queries at 1, 2, 3 |
| --- | --- | --- | --- | --- |
| `--full-stack` | 29S 71B, 2.2 s, 35 MB | 90S 151B, 13.3 s, 62 MB | 220S 426B, 51.1 s, 127 MB | 497, 2965, 10452 |
| `--full-stack --assume-level` | 29S 43B, 2.1 s, 35 MB | 90S 88B, 12.9 s, 61 MB | 220S 219B, 46.0 s, 123 MB | 470, 2908, 10279 |
| no flag (the stack without levels) | 29S 43B, 1.8 s, 36 MB | 90S 88B, 11.5 s, 60 MB | 220S 219B, 43.2 s, 114 MB | 469, 2871, 10029 |
| `--assume-aligned --assume-no-wrap` | 29S 15B, 1.6 s, 35 MB | 69S 26B, 3.2 s, 38 MB | 113S 42B, 5.3 s, 40 MB | 304, 728, 1289 |
| `--full-stack` and all three flags | 29S 15B, 1.9 s, 35 MB | 69S 26B, 3.5 s, 38 MB | 113S 42B, 5.5 s, 42 MB | 373, 825, 1429 |

The last two give the same specifications, up to the full stack's permission resource and a
renaming.

## Tests the path condition already decides

`cse-memory/lib/cse_states/Fast.ml` skips the solver questions that a fact of the path condition
answers by itself. Each layer of the memory model that tests a guard (`BlockTree.ml`,
`CseMemory.ml`, `Cuts.ml`, `Node.ml`, `PermLayer.ml` and `FreeOverride.ml`, in
`cse-memory/lib/cse_states/`; the empty block's miss, `MissAtZero.ml`, tests none) takes `Delayed`
and the runtime of `if%sat` and `if%ent` from it, so it acts in every mode, not only in `act`. The
set of defined lists above the map (`cse-memory/lib/stacks/Defined.ml`, `../defined/README.md`) asks
the monad directly: its entailment of an element's range and its check of a fact against the path
condition.

- **What it skips.** The fact is a test's guard, or its negation, among the path condition's
  facts. A guard is looked up as written and as the monad reduces it before it records a fact,
  which is the form the path condition holds it in. With the negation held, a branch takes the
  else side and a satisfiability check fails, without a question. With the guard held, an
  entailment holds without a question, and a branch asks only whether the guard is
  satisfiable, not whether its negation is. A guard that reduces to `true` or `false`, which the
  monad answers from the literal without the solver, and a guard the path holds both ways go to
  the monad, as does every other test (`../../FINDINGS.md` §1.25).
- **What it keeps.** The monad's answers, on every path of every suite run, those whose
  condition is unsatisfiable included: a build that also put each test it answered to the
  monad found the same answer in all 10,613, over `testACT.sh --all` (with no other flag,
  `--full-stack` and `--cuts`), `testVerif.sh`, `testConcrete.sh`, `testDefined.sh` and
  `../amazon`'s `bugs` and `default` targets, 26 of them on a path whose condition is
  unsatisfiable. Their outputs are unchanged. So are this directory's 76 runs at 1 and 2 (its 19
  programs, on both stacks): the same counts, and the same `.gillian/specs.json` byte for byte.
- **What it saves**, on the six programs, each run without these skips and then with them,
  cell by cell: the solver's queries, and the largest peak memory at 3. Run on 2026-12-23, when a
  pointer's move did not yet wrap its offset, so its counts are not those of the table above. With
  `--assume-aligned --assume-no-wrap`, with or without the other flags, it saves none at 1 and
  about 1% at 2 and 3.

  | configuration | queries at 1 | queries at 2 | queries at 3 | peak memory at 3 |
  | --- | --- | --- | --- | --- |
  | `--full-stack` | 565, 518 (−8.3%) | 3385, 3185 (−5.9%) | 11724, 11080 (−5.5%) | 170 MB, 160 MB |
  | `--full-stack --assume-level` | 538, 491 (−8.7%) | 3328, 3128 (−6.0%) | 11551, 10907 (−5.6%) | 160 MB, 151 MB |
  | no flag | 564, 490 (−13.1%) | 3337, 3091 (−7.4%) | 11397, 10673 (−6.4%) | 149 MB, 141 MB |
  | `--assume-aligned --assume-no-wrap` | 304, the same | 725, 720 (−0.7%) | 1288, 1273 (−1.2%) | 43 MB, 42 MB |
  | `--full-stack` and all three flags | 373, the same | 822, 817 (−0.6%) | 1428, 1413 (−1.1%) | 44 MB, 43 MB |

  Its effect on the time is smaller than the variation of these runs (up to 7.5% between the
  three runs of one program at 3), so it is not given.

## The fixes, as this instance writes them

| miss | fix (each alternative its own path) | Gillian-C |
| --- | --- | --- |
| the permission (the full stack) | `<mem_perm>(l; q)`, `q` fresh | none: each cell carries `Freeable` |
| `valid_pointer` without the bound | `<mem_bounds>(l; n)`, `n` fresh | none |
| a load's cells | `<mem_single>(l, o, ch; v)`, `v` fresh, an integer of the chunk's type in the chunk's range; at the pointer chunk first a pointer `{{ l', o' }}`, `o'` in `[0, 2^64)`, then an integer in the signed 64-bit range | an integer; at `Mptr` a pointer or null |
| a store's cells | the load's, or undefined bytes `<mem_hole>(l, o, o + size)` | undefined bytes, then the load's |
| `free` not covered | the permission and the bound where missing, and each gap as undefined bytes or a byte array of fresh contents at `"int8unsigned"` | none |
| the move's window | the permission (the full stack), then undefined bytes or a byte array | none |
| a callee's precondition at a call | none | the cells, as for a load |

- **A fix of a miss at a location the path does not resolve also states that the two
  locations are one**, as CSE's `k(base e) = k(e)` does (`fix_facts`,
  `cse-memory/lib/cse_states/CseMemory.ml`).
  - The path learns the equation where the map takes a fresh location for the index, and keeps
    it through the retry. The anti-frame, from which the precondition is made, receives only
    the fix.
  - Gillian's map lifts a fix at the fresh location (`combinators/PMap.ml:564`–`:566`), and
    Gillian's fix has no atom for a fact (`combinators/Fix.ml:7`–`:9`). So the fact travels in
    the fix as a typing of the formula at `BooleanType`, which `get_fixes` in
    `lib/MonadicSMemory.ml` turns back into the fact.
  - Without it, the precondition names a location that nothing ties to the pointer, and the
    specification cannot be turned into a matching plan. transformers' C stack shows this
    (`../../FINDINGS.md` §1.20).
- **The integer of a load's fix states the chunk's range**, as CSE's `sin_range` does: the
  test the load branches on (`fix_values`, `cse-memory/lib/cse_states/BlockTree.ml`). It travels as
  the location fact does. So the load retried after the fix reads the integer as it is, on one
  path, as CSE's `g3_one_path` checks.
- **A block held under another name is not found.** The map looks a block up by its location's
  name (`PMap.ALocImpl`, `cse-memory/lib/cse_states/CseMemory.ml`), as Gillian-C's heap does. So
  where a callee's precondition names a location that is not a block the caller holds under that
  name, the consume misses, and an alias between the two locations is not explored.
  - Against Gillian's branching lookup (`PMap.BaseImplSat`, a branch per stored location), run
    on the same programs at `--bi-unroll` 1 to 3, it gives the same success specifications.
  - It does not give `bst.c`'s `e_remove` 5 bug specifications at 2 and 17 at 3, each one
    where `t->right` lies in `t`'s own block and `d_find_min` reads it at a misaligned offset.
  - It does not give `dll.c`'s `d_listAppend` its one bug specification at 2 and 3, which takes
    `x`'s block to be the block `a_makeNode` has just allocated, something no run reaches.
  - `bst.c` at 2 takes 4 s here, 21 s with the branching lookup.
- **An abort vanishes in `act`.** CSE derives nothing from it (`vanish_aborts`,
  `cse-memory/lib/cse_states/CseMemory.ml`). An error still gives its bug specification.

## The table programs

Fixes in the order a run takes them on the full stack, each the fix `[BiAbductionChecks.v]`
states for the same miss; without levels a run takes the same fixes less the permission.
Counts are success and bug specifications at `--bi-unroll` 1 and 2.

| program | fixes | Gillian-C3 | Gillian-C3, `--full-stack` | Gillian-C |
| --- | --- | --- | --- | --- |
| `l.c`, a load | the permission and the location (`m1_load`); an integer (`m4_load_size`) | 1S 2B, 1S 2B | 1S 3B, 1S 3B | 1S 1B, 1S 1B |
| `s.c`, a store | the permission and the location (`m1_any_level`); an integer or undefined bytes (`m6_store_size`) | 1S 2B, 2S 2B | 1S 3B, 2S 3B | 1S 1B, 2S 1B |
| `ll.c`, a `long` load | the permission and the location; a pointer or an integer (`m4_load_ptr_chunk`) | 1S 2B, 2S 2B | 1S 3B, 2S 3B | 1S 1B, 1S 1B |
| `h.c`, `free` | the permission, the bound and the location (`m8_free_absent`); the block as undefined bytes or a byte array | 1S 0B, 3S 1B | 1S 0B, 3S 2B | 1S 0B, 1S 1B |
| `g.c` | `m1_load`, `m4_load_size`, `m9_g_bounds`, `m9_g_tail` | 0S 2B, 7S 3B | 0S 3B, 7S 5B | 0S 1B, 0S 2B |
| `f.c` | `m1_load`; a short at `o(p + 2)`; the bound and the gap below the short (`m9_f_bounds_gap`); the tail (`m9_f_tail`) | 0S 2B, 12S 3B | 0S 3B, 12S 5B | 0S 1B, 0S 2B |
| `m.c`, `memcpy` | the source's permission and location (`m10_move_absent`) and cells (`m12_move_cells`); the destination's (`m13_move_dst_absent`, `m13_move_dst_cells`) | 3S 4B, 4S 4B | 3S 8B, 4S 8B | 0S 0B, 0S 0B |
| `d2.c` | two loads (§"Where the differences come from", F2) | 3S 2B, 7S 2B | 3S 3B, 7S 3B | 1S 1B, 2S 1B |

- **A load's bug specifications are one per check that fails**: the level below what the
  access needs (on the full stack), the offset not a multiple of the chunk's alignment, and
  `p` null (the runtime's assert). `l`'s at the default, with `--full-stack`:
  - `! ((o mod 4) == 0)` with `1 <= q`;
  - `q < 1`;
  - `p == NULL`.

  Without levels, the first without `1 <= q`, and the third.
- **What C cannot reach under `act`.**
  - The misses of `valid_pointer` (`m1_valid`, `m3_valid`) and the runs behind `if (p != 0)`
    (`m2_load`, `m5_load_cell`, `m7_store_cell`, `m9_perm_gap`, `m9_perm_only`) cannot be
    reached: the bi-abduction runtime compares a pointer with `NULL` without asking the memory
    (`runtime/binops_archi64_bi_exec.gil`, `i__binop_cmplu_eq`, as Gillian-C's).
  - `drop_perm` has no C construct.
  - `fresh_key_*` arise from no run from no precondition.
  - Each of these is checked on the memory instead, in `test/biabduction/test_fixes.ml`.
- **`g` at `--bi-unroll 4` gives eight success specifications.** Gillian-C gives none at bounds 1
  to 4: its `free` has no fix.
  - **CSE's `g_inferred_spec`** is the one where the tail is undefined bytes, here two: one where
    4 divides the tail's width and one where it does not (F9). Each precondition holds
    `<mem_perm>`, `<mem_single>` at the offset of `p` with the value in the `int` range,
    `<mem_bounds>` and `<mem_hole>` from `p + 4` to the bound, and its postcondition
    `<mem_freed>` with `1 <= q`, `3 <= q`, `4 < n`, the offset 0, and the location fact.
  - **The others:**
    - the bound exactly 4 (CSE's other specification);
    - the tail a byte array (CSE's other fix);
    - four whose precondition contradicts their postcondition (F3): two beside the undefined
      tail, whose pre- and postcondition take opposite sides of whether 4 divides its width
      (F9), and two beside the byte array, whose precondition has `p + 4` wrap round below `p`
      (F2) where the postcondition has `p`'s offset 0.
  - **The offsets in its preconditions are written `(2^64 + (o mod 2^64)) mod 2^64`.** The
    anti-frame, which holds none of the path's facts, takes each fix's offset modulo 2^64 when
    it is produced. In the four whose pre- and postcondition agree, the precondition's own
    facts make it `o`.

## Gillian-C's examples/act

Per procedure. S and B are the success and bug specifications. Both tools run on this
branch's engine, and Gillian-C3 on the full stack (`--full-stack`). Without it each procedure
has its bug specifications less the "level too low" column (§"The stack `act` runs on").

The bug kinds count Gillian-C3's bug specifications by the check whose failure each records,
read from its postcondition:
- **level too low**: the level below what the access needs (read 1, write 2, free 3);
- **misaligned**: the offset not a multiple of the chunk's alignment;
- **runtime assert**: the runtime's segmentation-fault assert, a null pointer used;
- **`free` not at offset 0**: the runtime's `fail [free]`.

The other columns count Gillian-C3's specifications of each kind, each specification under the
first kind that applies, in this order:
- **pre contradicts post**: the pure facts of its precondition are satisfiable and those of its
  pre- and postcondition together are not. Checked with z3 on the facts written in integer
  arithmetic, so the count is a lower bound.
- **duplicate**: equal to another specification of the procedure up to a renaming of logical
  variables and locations.
- **twin**: equal to another once the read value's wrap is replaced by the value itself and its
  range dropped.
- **offset wraps round**: its postcondition entails that an offset taken modulo 2^64 differs
  from the offset.

One column is counted on its own: **paths ended at a call**, a callee's precondition missing
at a call, which this instance answers with no fix, so the path ends (F7).

Below each table, per program: the specifications, the wall-clock time of the whole `act`
command (compilation included) and its peak resident memory, the median of three runs.
Gillian reports memory per run, not per procedure. The counts are of 2026-12-23, the times and
memory of 2026-12-25.

### `--bi-unroll 1`

| program | procedure | tests | Gillian-C S | B | Gillian-C3 S | B | of B: level too low | misaligned | runtime assert | `free` not at offset 0 | pre contradicts post | duplicate | twin | offset wraps round | paths ended at a call |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `sll.c` | `listAppend` | 2 | 2 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listConcat` | 4 | 4 | 0 | 2 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listCopy` | 2 | 2 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listDispose` | 2 | 1 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listLength` | 2 | 2 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listPrepend` | 4 | 4 | 2 | 4 | 6 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `b_listConcat` | 4 | 3 | 0 | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `c_listPrepend` | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `d_listAppend` | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `e_listCopy` | 2 | 1 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `f_PeekPreviousUnsafe` | 2 | 0 | 2 | 0 | 4 | 1 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `f_peekNextUnsafe` | 2 | 0 | 2 | 0 | 4 | 1 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `f_peekUnsafe` | 2 | 1 | 1 | 1 | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `b_insert` | 4 | 2 | 1 | 2 | 5 | 2 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `c_enqueue` | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `d_peek` | 2 | 2 | 0 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `e_dequeue` | 2 | 0 | 1 | 0 | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `kvmap.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `kvmap.c` | `b_get` | 2 | 1 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `kvmap.c` | `b_put` | 2 | 0 | 0 | 0 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sort.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sort.c` | `b_listPrepend` | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sort.c` | `c_insert` | 2 | 0 | 0 | 0 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sort.c` | `d_sort` | 2 | 1 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `b_insert` | 2 | 0 | 0 | 0 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `c_find` | 2 | 1 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `d_find_min` | 2 | 1 | 1 | 0 | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `e_remove` | 2 | 1 | 0 | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `peek_left_unsafe` | 2 | 0 | 2 | 0 | 4 | 1 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `peek_right_unsafe` | 2 | 0 | 2 | 0 | 4 | 1 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `peek_unsafe` | 2 | 1 | 1 | 1 | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |

| program | Gillian-C | Gillian-C3 |
| --- | --- | --- |
| `sll.c` | 15S 2B, 0.12 s, 33 MB | 10S 18B, 0.6 s, 35 MB |
| `dll.c` | 6S 5B, 0.14 s, 34 MB | 6S 15B, 0.43 s, 34 MB |
| `priQ.c` | 5S 2B, 0.13 s, 34 MB | 5S 10B, 0.31 s, 34 MB |
| `kvmap.c` | 2S 0B, 0.11 s, 33 MB | 2S 4B, 0.18 s, 34 MB |
| `sort.c` | 2S 0B, 0.11 s, 33 MB | 2S 4B, 0.2 s, 34 MB |
| `bst.c` | 5S 6B, 0.16 s, 34 MB | 4S 20B, 0.46 s, 34 MB |

### `--bi-unroll 2`

| program | procedure | tests | Gillian-C S | B | Gillian-C3 S | B | of B: level too low | misaligned | runtime assert | `free` not at offset 0 | pre contradicts post | duplicate | twin | offset wraps round | paths ended at a call |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `sll.c` | `listAppend` | 2 | 3 | 0 | 2 | 6 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listConcat` | 4 | 6 | 0 | 4 | 12 | 6 | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listCopy` | 2 | 3 | 0 | 4 | 5 | 2 | 2 | 1 | 0 | 2 | 0 | 0 | 1 | 0 |
| `sll.c` | `listDispose` | 2 | 1 | 1 | 1 | 5 | 2 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listLength` | 2 | 3 | 0 | 2 | 5 | 2 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sll.c` | `listPrepend` | 4 | 6 | 2 | 6 | 6 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `b_listConcat` | 4 | 3 | 0 | 5 | 8 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `c_listPrepend` | 2 | 3 | 0 | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `d_listAppend` | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| `dll.c` | `e_listCopy` | 2 | 2 | 0 | 1 | 5 | 2 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `f_PeekPreviousUnsafe` | 2 | 1 | 2 | 1 | 6 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `f_peekNextUnsafe` | 2 | 1 | 2 | 1 | 6 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dll.c` | `f_peekUnsafe` | 2 | 1 | 1 | 1 | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `b_insert` | 4 | 5 | 1 | 13 | 14 | 6 | 7 | 1 | 0 | 10 | 0 | 0 | 2 | 0 |
| `priQ.c` | `c_enqueue` | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| `priQ.c` | `d_peek` | 2 | 2 | 0 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `priQ.c` | `e_dequeue` | 2 | 0 | 2 | 12 | 5 | 2 | 1 | 1 | 1 | 8 | 0 | 0 | 0 | 0 |
| `kvmap.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `kvmap.c` | `b_get` | 2 | 3 | 0 | 4 | 9 | 4 | 5 | 0 | 0 | 6 | 0 | 0 | 0 | 0 |
| `kvmap.c` | `b_put` | 2 | 2 | 0 | 8 | 10 | 5 | 5 | 0 | 0 | 8 | 0 | 0 | 1 | 0 |
| `sort.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sort.c` | `b_listPrepend` | 2 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sort.c` | `c_insert` | 2 | 2 | 0 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `sort.c` | `d_sort` | 2 | 2 | 0 | 1 | 5 | 2 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `a_makeNode` | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `b_insert` | 2 | 1 | 0 | 1 | 9 | 4 | 5 | 0 | 0 | 4 | 0 | 0 | 0 | 0 |
| `bst.c` | `c_find` | 2 | 2 | 0 | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `d_find_min` | 2 | 2 | 1 | 3 | 6 | 2 | 2 | 2 | 0 | 2 | 0 | 0 | 1 | 0 |
| `bst.c` | `e_remove` | 2 | 1 | 0 | 1 | 3 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 15 |
| `bst.c` | `peek_left_unsafe` | 2 | 1 | 2 | 1 | 6 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `peek_right_unsafe` | 2 | 1 | 2 | 1 | 6 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `bst.c` | `peek_unsafe` | 2 | 1 | 1 | 1 | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |

| program | Gillian-C | Gillian-C3 |
| --- | --- | --- |
| `sll.c` | 22S 3B, 0.2 s, 34 MB | 19S 39B, 1.37 s, 38 MB |
| `dll.c` | 12S 5B, 0.18 s, 33 MB | 13S 30B, 0.98 s, 37 MB |
| `priQ.c` | 8S 3B, 0.23 s, 34 MB | 28S 21B, 5.01 s, 62 MB |
| `kvmap.c` | 6S 0B, 0.11 s, 34 MB | 13S 19B, 2.07 s, 42 MB |
| `sort.c` | 7S 0B, 0.14 s, 33 MB | 6S 7B, 0.5 s, 36 MB |
| `bst.c` | 10S 6B, 0.2 s, 34 MB | 11S 35B, 3.35 s, 49 MB |

## Where the differences come from

Each difference above is a sum of the following. Each says whose it is: CSE's table or rule,
Gillian's engine, or this instance's own choice. None is this instance's alone.

- **F1. A read of a value outside the chunk's range returns its wrap.**
  - CSE's rule: a single holds every value that wraps to the cell (`[IntSingle.v]`). A fix's
    value states the chunk's range (`[BiAbductionInstance.v] [single_fixes]`), so a read of a
    fixed cell does not fork on it.
  - Twins of this kind: 0 at 1 and at 2.
- **F2. An offset past 2^64 wraps round.**
  - A field at `p + 8`, with `p`'s offset in `[0, 2^64)`, may lie below `p`, so the block splits
    on the order of its fields.
  - CSE's rule: offsets are taken modulo 2^64 at the pointer boundary
    (`[PointerAllocMap.v] [ptrofs_z]`), and a fix gives no bound.
  - Gillian-C's offsets are unbounded and never wrap.
  - `d2.c` shows it: 7 success specifications here at 2, against Gillian-C's 2.
- **F3. The anti-frame branches on its own.**
  - Gillian's engine (`../../FINDINGS.md` §1.19): the anti-frame is a state into which each fix
    is produced with none of the path's facts, so it can take a side of F2 the path did not.
  - Specifications whose precondition contradicts their postcondition: 0 at 1, 40 at 2.
- **F4. A retried action forks only where its miss did.**
  - Gillian's engine retries a fixed action from the state of the branch that missed
    (`biabduction/BiState.ml:466`–`:489`). So a miss on each side of F2's order is fixed and
    retried on that side alone.
  - Exact duplicates: 0 at 1 and at 2.
- **F5. Fix alternatives CSE's table has and Gillian-C's lacks**: undefined bytes or a byte
  array, an integer of unknown value at the pointer chunk, and `free`'s fixes.
  - CSE's table.
  - `e_dequeue` in `priQ.c` gives 12 success specifications at 2, Gillian-C none: its `free`
    has no fix.
- **F6. A fixed action's errors.**
  - CSE's rules give the errors: the level is a fresh `q`, and the alignment test is kept.
  - Gillian's engine writes each error as its own bug specification, from the state of the
    branch that raised it, so each states the condition its check failed on
    (`../../FINDINGS.md` §1.18).

    | bug specifications | at 1 | at 2 |
    | --- | --- | --- |
    | level too low | 28 | 63 |
    | misaligned | 28 | 62 |
    | runtime assert | 15 | 25 |
    | `free` not at offset 0 | 0 | 1 |

  - Each of the level and alignment ones is at one of the runtime's memory actions; none is a
    callee's bug specification used at a call.
  - Gillian-C's bug specifications here are all runtime asserts and two `fail [free]`.
- **F7. A callee's precondition missing at a call.**
  - CSE's rule: no fix.
  - Paths ended there at 2: `d_listAppend` 1, `c_enqueue` 4, `e_remove` 15. `e_remove`
    takes 1.9 of `bst.c`'s 3.4 s.
  - Gillian-C fixes such misses: 16 at 2.
- **F8. The fork count of an action's results.**
  - Gillian's engine counts only an action's first result towards `--bi-unroll`
    (`../../FINDINGS.md` §1.21).
  - The integer alternative at the pointer chunk is a fresh variable here, where Gillian-C's
    null is the literal 0. So reaching `NULL` costs a fork here.
  - At 1 this instance therefore loses success specifications Gillian-C has, for instance
    `listAppend`'s.
  - **Specifications an unroll drops in this way, and the unroll that gives them.** Found by
    comparing with upstream's engine, which held other copies of these results, the copy it
    dropped among them, on 2026-12-01 ("This engine beside upstream's", below), and not
    measured again on this instance as it is now.

    | program | procedure | dropped at | specifications | given at |
    | --- | --- | --- | --- | --- |
    | `table/d2.c` | `k` | 1 | 1 | 2 |
    | `table/d2.c` | `k` | 2 | 1 | 3 |
    | `sll.c` | `listCopy` | 2 | 1 | 3 |
    | `bst.c` | `d_find_min` | 2 | 1 | 3 |
    | `kvmap.c` | `b_get`, `b_put` | 2 | 1 each | 3 |
    | `priQ.c` | `b_insert` | 2 | 1 | 3 |

- **F9. Undefined bytes beside a run at a wider chunk join it only where the chunk's width
  divides theirs.**
  - CSE's rule: undefined bytes, as zeros, merged with a run at a chunk are that many
    undefined values at the chunk where its width divides theirs, and stay beside the run
    otherwise (`[CompactNode.v] [uniform_at]`; `uniform_beside`,
    `cse-memory/lib/cse_states/Node.ml`). At a symbolic width the merge branches on the
    divisibility. Gillian-C's merge does not branch: undefined bytes beside an array are a partly
    undefined summary, and zeros join an array at any width
    (`Gillian-C/lib/SHeapTree.ml:269`–`:319`).
  - A fix of undefined bytes beside a cell another fix gave meets it, in the anti-frame and in
    the state. In `g`, `free`'s fix of the tail as undefined bytes, beside the integer at `p`,
    branches on whether 4 divides the tail's width, so the one specification with an undefined
    tail is four. Two of them have a precondition that contradicts their postcondition: the
    anti-frame branches without the path's fact that `p`'s offset is 0 (F3).
  - The specifications of `priQ.c`'s `e_dequeue` and of `sll.c`'s `listDispose`, which free a
    node, branch in the same way.

## Flags that cut cases in bi-abduction

Three flags of `gillian-c3`, off by default. Without them `testACT.sh` checks `expected.txt`;
`testACT.sh --cuts` runs with all three and checks `expected-cuts.txt`. A run on the stack
without levels has no level to test, so `--assume-level` changes nothing there, and its
`expected-cuts.txt` lines are those of `--full-stack` with the three flags.

| flag | what it assumes | where the test is |
| --- | --- | --- |
| `--assume-aligned` | an access's offset is a multiple of its chunk's size | the load's and the store's alignment test (`access_window`, `cse-memory/lib/cse_states/BlockTree.ml`), the only alignment test with a failing side |
| `--assume-level` | a block's level reaches what the action needs | the load (1), the store (2), the move's source (1) and destination (2) (`with_level`, `cse-memory/lib/cse_states/PermLayer.ml`), `drop_perm` (3), `free` (3, `free_test`, `cse-memory/lib/cse_states/PermLayer.ml`) |
| `--assume-no-wrap` | an offset or a size crossing the pointer boundary lies in `[0, 2^64)` | `wrap` (`cse-memory/lib/cse_states/CseMemory.ml`): every access's offset, a stored pointer's offset, the move's offsets and size, an allocation's size, and a window resource's start in a consume or a produce; and `EXTERN_wrap_offset` (`cse-memory/lib/External.ml`): the offset of a pointer the program moves |

- **What a cut does** (`cse-memory/lib/cse_states/Cuts.ml`). At a test it takes the passing side
  wherever that side is satisfiable, and adds it to the path. It takes the failing side only where
  the passing side is unsatisfiable and the failing side satisfiable, so only where failure is
  certain. Where the solver answers neither, the test branches as without the flag. The level
  a fix gives stays a fresh one: a specification states the level its function needs.
- **Why that is sound here and nowhere else.** `act` is under-approximate: each outcome it
  reports has a concrete run under every valuation of its path condition. Leaving an outcome
  unexplored keeps that, and so does adding a fact to a path. Verification and symbolic
  testing are over-approximate, and leaving a failing side unexplored would hide a failure.
  `verify`, `wpst` and the bulk commands refuse the flags (exit 124), and a cut does nothing
  outside bi-abduction.
- **Where an assumption shows.** In the postcondition, as every fact a path learns does: the
  precondition is made from the anti-frame, which holds the fixes alone
  (`../../FINDINGS.md` §1.19). Without a flag, the alignment and the level of every successful
  access already stand in its postcondition; a cut removes the failing case beside it.

**What they buy** on the full stack, the six programs, each run alone, the median of three,
success/bug, time, peak memory, and the solver's queries at 2. Run on 2026-12-25.

| configuration | 1 | 2 | 3 | queries at 2 |
| --- | --- | --- | --- | --- |
| no flag | 29S 71B, 2.18 s, 35 MB | 90S 151B, 13.28 s, 62 MB | 220S 426B, 51.08 s, 127 MB | 2965 |
| `--assume-aligned` | 29S 43B, 1.84 s, 36 MB | 90S 89B, 11.77 s, 62 MB | 220S 274B, 46.79 s, 128 MB | 2887 |
| `--assume-level` | 29S 43B, 2.06 s, 35 MB | 90S 88B, 12.94 s, 61 MB | 220S 219B, 45.98 s, 123 MB | 2908 |
| `--assume-no-wrap` | 29S 71B, 2.19 s, 35 MB | 69S 127B, 4.19 s, 38 MB | 113S 191B, 6.85 s, 44 MB | 971 |
| all three | 29S 15B, 1.90 s, 35 MB | 69S 26B, 3.48 s, 38 MB | 113S 42B, 5.54 s, 42 MB | 825 |
| Gillian-C | 35S 15B, 0.77 s, 34 MB | 65S 17B, 1.06 s, 34 MB | 86S 22B, 1.72 s, 35 MB | 173 |

**What they cost** on the full stack, specification by specification, against the run without
flags: the fourteen programs at 1 and 2, the six at 3 and `g` at 4, 35 runs to a
configuration. Run on 2026-12-23, twice, with the same counts.

- **What is counted.** A success specification here is one pair of a precondition and a
  postcondition as `act` prints it. The runs without flags print 410. `act`'s own count of
  them is 395: it counts once each of 15 specifications that it prints with two pairs, 9 of
  `priQ.c`'s `e_dequeue`, 3 of `sll.c`'s `listDispose` and 3 of `f.c`'s `f`. The same runs
  give 711 bug specifications, by the kinds above: 255 misaligned, 323 of a level too low,
  104 runtime asserts, where a null pointer is used, 8 of `m.c`'s whose source is null, and
  21 others.
- **When two specifications are the same.** A flagged specification counts as an unflagged
  one when the two are equal up to a renaming once each wrap
  `((2^64 + (x mod 2^64)) mod 2^64)` is replaced by `x` and the assumed facts are set aside,
  or, failing that, when the flagged facts are equivalent (z3) to the unflagged ones with the
  assumed facts added.
- **`--assume-aligned`:** every one of the 410 success specifications stays; the 255
  misaligned bug specifications go, and nothing else.
- **`--assume-level`:** every success specification stays; the 323 bug specifications of a
  level too low go, and nothing else.
- **`--assume-no-wrap`:** 410 success specifications become 271, and 395 become 256 by
  `act`'s count. 231 stay, their offsets written unwrapped. 179 have no flagged counterpart
  at their bound:
  - 119 whose precondition contradicts their postcondition (F3);
  - 25 that state an offset wrapping round (F2), such as `d2.c`'s fields below `p`;
  - 35 that state neither:
    - 25 that come back in another form. With 5 of the 119 they are the 30 of `f.c`'s `f`
      (6), `priQ.c`'s `e_dequeue` (18) and `sll.c`'s `listDispose` (6), which the flagged
      runs give with the offset written as the length of the byte list below it. In both
      forms each branches on whether the chunk's width divides an undefined tail's (F9);
    - 8 that come back at a higher bound, 6 at the next and 2 at the one after it:
      `priQ.c`'s `b_insert` 4, and `kvmap.c`'s `b_put` 3 and `b_get` 1, as the flagged runs
      of the two programs at 4 and 5 show. Without the flag a store or a load on their path
      has several results, one per layout the wrap allows, and theirs is not the first;
      with it the layouts are gone, theirs is the first, and only an action's first result
      raises the fork count (`../../FINDINGS.md` §1.21);
    - 2 of `m.c`, which stay but for one fact of the source's offset `o` that the
      comparison does not set aside, `(2^64 + (o mod 2^64)) mod 2^64 < o + 4`, which holds
      once the offset is unwrapped.

  Of the 271 flagged success specifications, 40 have no unflagged counterpart:
  - the 30 in the other form, 5 of them with a precondition that contradicts its
    postcondition;
  - `m.c`'s 2;
  - 8 that state fields in their order with no wrap, where the unflagged runs have them
    wrapped round: `d2.c`'s `k` 2, `sll.c`'s `listCopy` 2, `dll.c`'s `e_listCopy` 1,
    `sort.c`'s `d_sort` 1 and `bst.c`'s `d_find_min` 2.

  The bug specifications go from 711 to 452: misaligned from 255 to 162, level too low
  from 323 to 182, runtime asserts from 104 to 92, and the others from 21 to 8. `m.c`'s 8
  stay.
- **All three:** the successes of `--assume-no-wrap`, specification for specification, and
  108 bug specifications: the 92 runtime asserts, `m.c`'s 8 and 8 others.
- **`g` at 4:** CSE's `g_inferred_spec` is inferred with every flag, the same four resources
  (`<mem_perm>`, `<mem_single>` at the offset of `p`, `<mem_bounds>`, `<mem_hole>` from `p + 4`
  to the bound). With `--assume-no-wrap` its offsets are `o` and `o + 4` where the run without
  flags writes them wrapped. With `--assume-no-wrap` the two specifications whose
  precondition contradicts their postcondition beside the byte array go, as their `p + 4`
  wraps round; the two beside the undefined tail stay (F9), as do the bound exactly 4 and the
  byte-array tail.

## This engine beside upstream's

Gillian-C3's counts on the full stack, success and bug, with the time and peak memory of each
run, on upstream's engine (`9f4297c6`) and on this branch's (`406d8cc3`), at `--bi-unroll` 1 and
2. Run on 2026-12-01, and not measured again on this instance as it is now: its counts are not
those of the tables above, and what it shows is the difference the engine makes.

| program | `9f4297c6`, 1 | `406d8cc3`, 1 | `9f4297c6`, 2 | `406d8cc3`, 2 |
| --- | --- | --- | --- | --- |
| `table/l.c` | 1S 2B, 0.11 s, 34 MB | 1S 3B, 0.10 s, 35 MB | 1S 2B, 0.11 s, 35 MB | 1S 3B, 0.10 s, 35 MB |
| `table/s.c` | 1S 2B, 0.11 s, 34 MB | 1S 3B, 0.11 s, 35 MB | 2S 2B, 0.12 s, 34 MB | 2S 3B, 0.12 s, 35 MB |
| `table/ll.c` | 1S 2B, 0.14 s, 34 MB | 1S 3B, 0.12 s, 34 MB | 2S 2B, 0.15 s, 35 MB | 2S 3B, 0.13 s, 35 MB |
| `table/h.c` | 1S 0B, 0.08 s, 34 MB | 1S 0B, 0.08 s, 35 MB | 3S 2B, 0.12 s, 34 MB | 3S 2B, 0.12 s, 35 MB |
| `table/g.c` | 0S 2B, 0.11 s, 35 MB | 0S 3B, 0.10 s, 35 MB | 4S 4B, 0.60 s, 39 MB | 4S 5B, 0.58 s, 39 MB |
| `table/f.c` | 0S 2B, 0.14 s, 35 MB | 0S 3B, 0.13 s, 35 MB | 5S 4B, 1.67 s, 46 MB | 5S 5B, 1.63 s, 46 MB |
| `table/m.c` | 3S 4B, 0.30 s, 35 MB | 3S 8B, 0.26 s, 36 MB | 4S 4B, 0.29 s, 36 MB | 4S 8B, 0.28 s, 36 MB |
| `table/d2.c` | 7S 2B, 0.62 s, 37 MB | 3S 3B, 0.42 s, 36 MB | 15S 2B, 1.02 s, 40 MB | 7S 3B, 0.71 s, 38 MB |
| `sll.c` | 10S 10B, 0.87 s, 37 MB | 10S 18B, 0.67 s, 37 MB | 23S 25B, 1.87 s, 42 MB | 19S 39B, 1.55 s, 42 MB |
| `dll.c` | 6S 10B, 0.54 s, 36 MB | 6S 15B, 0.43 s, 35 MB | 13S 20B, 1.36 s, 39 MB | 13S 30B, 1.12 s, 40 MB |
| `priQ.c` | 5S 6B, 0.35 s, 35 MB | 5S 10B, 0.32 s, 35 MB | 33S 19B, 5.94 s, 70 MB | 21S 21B, 4.55 s, 64 MB |
| `kvmap.c` | 2S 2B, 0.18 s, 35 MB | 2S 4B, 0.17 s, 35 MB | 25S 19B, 3.83 s, 55 MB | 13S 19B, 2.24 s, 46 MB |
| `sort.c` | 2S 2B, 0.22 s, 35 MB | 2S 4B, 0.20 s, 35 MB | 6S 4B, 0.69 s, 37 MB | 6S 7B, 0.53 s, 37 MB |
| `bst.c` | 4S 13B, 0.53 s, 36 MB | 4S 20B, 0.48 s, 37 MB | 15S 48B, 11.50 s, 102 MB | 11S 35B, 4.12 s, 56 MB |

## Not established

- Peak memory per procedure.
- The kinds of the table programs' success specifications, beyond `g` at 4.
