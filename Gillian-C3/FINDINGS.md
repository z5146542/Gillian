# What building Gillian-C3 found in Gillian

Behaviours of Gillian's core and of Gillian-C met while building this instance, kept so that
each can be reported or fixed later. None has been reported upstream.

File and line numbers are at commit `9f4297c6`, the commit this branch starts from, except in
the paragraphs headed "This branch", which cite commit `406d8cc3`. Each entry says how it was
established:

- **reproduced**: a program in this directory shows it, and the entry names the program;
- **measured**: seen in runs whose inputs are not kept here;
- **read**: found by reading the source, and not run.

## Reproducing

```sh
dune build ./Gillian-C3 ./Gillian-C

# the four engine behaviours of section 1 (GillianCore alone)
./_build/default/Gillian-C3/test/gillian_findings.exe

# an integer program, on each instance
dune exec -- gillian-c  wpst Gillian-C3/examples/integers/<program>.c -l disabled
dune exec -- gillian-c3 wpst Gillian-C3/examples/integers/<program>.c -l disabled

# the verification program of 1.15, on each instance
dune exec -- gillian-c  verify Gillian-C3/examples/findings/nullary_in_invariant.c -l disabled
dune exec -- gillian-c3 verify Gillian-C3/examples/findings/nullary_in_invariant.c -l disabled

# the verification program of 1.16, on each instance
dune exec -- gillian-c  verify Gillian-C3/examples/findings/infeasible_path_outcomes.c -l disabled
dune exec -- gillian-c3 verify Gillian-C3/examples/findings/infeasible_path_outcomes.c -l disabled

# the verification program of 1.28, on each instance
dune exec -- gillian-c  verify Gillian-C3/examples/findings/signed_zero.c -l disabled
dune exec -- gillian-c3 verify Gillian-C3/examples/findings/signed_zero.c -l disabled

# the bi-abduction program of 1.17, on transformers' C stack (no result at 9f4297c6; on this
# branch it ends, with no specification for l) and on each instance
dune build ./transformers
dune exec -- t_c        act Gillian-C3/examples/findings/act_load.c -l disabled
dune exec -- gillian-c  act Gillian-C3/examples/findings/act_load.c -l disabled
dune exec -- gillian-c3 act Gillian-C3/examples/findings/act_load.c -l disabled

# the bi-abduction programs of 1.18 to 1.21 and 2.27, on each instance (act_ptr_eq_args.c
# with --bi-unroll 2)
dune exec -- gillian-c  act Gillian-C3/examples/findings/<program>.c -l disabled --specs-to-stdout
dune exec -- gillian-c3 act Gillian-C3/examples/findings/<program>.c -l disabled --specs-to-stdout

# the concrete runs of 1.22 to 1.24, 2.16 to 2.26 and 2.33, on each instance (<file> as each entry
# names it; --debug prints the final state or the error)
dune exec -- gillian-c  exec Gillian-C3/examples/<file>.c -l disabled --debug
dune exec -- gillian-c3 exec Gillian-C3/examples/<file>.c -l disabled --debug
```

Each program in `examples/integers/` asserts something C decides, said in its first comment.
Both columns were run on 2026-11-28.

| program | `gillian-c` | `gillian-c3` |
| --- | --- | --- |
| `input_range.c` | fails, at `x = 2147483648` | passes |
| `cast_unsigned_char.c` | fails | passes |
| `unsigned_add_wraps.c` | fails | passes |
| `literal_high_bit.c` | fails | passes |
| `literal_long.c` | fails | passes |
| `switch_negative_label.c` | fails | passes |
| `global_short.c` | stops: `unknown chunk : int16unsinged` | passes |
| `unsigned_compare.c` | fails | passes |
| `unsigned_shift_right.c` | fails | passes |
| `division_negative.c` | fails, at `x = -7` | passes |
| `division_by_zero.c` | internal error: `Division_by_zero` | stops at the division: `undefined_behaviour`, "division by zero" |
| `division_overflow.c` | divides, and reaches the `ASSERT` after it | stops at the division: `undefined_behaviour`, "signed division overflow" |
| `unsigned_less_than.c` | internal error: `cannot translate : <u` | passes |
| `unsigned_division.c` | internal error: `cannot translate : /u` | passes |
| `long_division.c` | internal error: `cannot translate : %l` | passes |
| `complement_and_long_compare.c` | internal error: `Unhandled unary operator : ~` | passes |
| `float_to_int.c` | fails, at `x = 1` | passes |

## 1. The core

### 1.1 A type learned on one branch reaches its sibling branches

**Reproduced:** `test/gillian_findings.ml`, case 1.

Two sibling branches of one `Delayed` computation: the first learns `l-len #x == 2`, the
second `typeof #x == Int`. `Pc.extend` reduces a learned fact against the computation's type
environment, and the reducer's typing extends that environment in place. The first branch
records `#x : List` in it, and the second branch's fact then reduces to `false`.

The second branch is satisfiable and is lost. In a symbolic run the shared environment is the
state's own, so the type reaches every path the step returns.

The shared environment can also end the run. **Measured** in the amazon suite's
`aws_byte_cursor_read_be16`: a read of two untyped bytes splits on whether they are an
integer's bytes or a pointer's. The integer branch learns `typeof (#b0 + #b1 * 256) == Int`,
which records `#b0 : Int` and `#b1 : Int` in the environment; the pointer branch holds
`#b1 : List` as a learned type. When the engine takes that branch back (`Pc.to_gpc`,
`monadic/MonadicSMemory.ml:69`–`:74`) it adds the type, finds `Int`, and raises "Type_env
update: Conflict". `cse-memory/test/type_env_conflict.ml` runs such a read through `Pc.to_gpc`. The
port gives each branch of that split its own copy of the environment (`own_type_env`,
`cse-memory/lib/cse_states/Node.ml`).

### 1.2 A learned disjunction over a variable's type keeps one side

**Reproduced:** `test/gillian_findings.ml`, case 2.

Learning `typeof #x == Int \/ (typeof #x == List /\ l-len #x == 2)` leaves the list side
alone: the reducer types the whole formula, infers `#x : List` from the second disjunct, and
reduces the first to `false`. `#x == 5` is then unsatisfiable on the path.

The reduction is not an equivalence, and it loses the paths where `#x` is an integer.

### 1.3 Entailment and satisfiability disagree on an element's type

**Reproduced:** `test/gillian_findings.ml`, case 3.

With `l-len #l == 2` and `typeof (l-nth(#l, 0)) == Int` both in the path, `Delayed.entails`
answers no to the second fact, while its negation is unsatisfiable. Without the length fact
both answers are right.

The answer is safe, but a `match%ent` on an element's type misses the branch the path proves.

**Because of 1.1 to 1.3** the port tests an element's kind when it reads it, and does not
assume "an integer or a pointer" when it produces an array.

### 1.4 The reducer treats `as_int` as exact

**Reproduced:** `test/gillian_findings.ml`, case 4, and `examples/integers/float_to_int.c` on
`gillian-c`.

`as_int` truncates. Two rewrites hold only for integral arguments:

- `Reduction.ml:1420`–`:1423` distributes it over a float sum and a float product;
- `Reduction.ml:1838`–`:1845` turns `as_int x == y` into `as_num y == x`.

With `0.4 < a, b < 0.6` the reducer makes `1 <= as_int (a + b)` unsatisfiable, and with
`0.25 < f < 0.75` it makes `as_int f == 0` unsatisfiable. Gillian-C converts a float to an
integer with `as_int` (`Gillian-C/runtime/unops_common.gil:24`), so it reports a
counterexample to `(int)(x / 2.0) == x / 2`.

The port's runtime never applies `as_int` to a symbolic float.

### 1.5 Integer division has two meanings

**Reproduced:** `examples/integers/division_negative.c` on `gillian-c`.

Two literals are divided with Zarith's `Z.div`, which truncates toward zero, in the expression
constructor (`GIL_Syntax/Expr.ml:228`) and in the concrete evaluator, which also takes the
remainder with `Z.(mod)` (`engine/concrete_semantics/CExprEval.ml:249`, `:250`). The solver's
encoding uses SMT-LIB's `div` and `mod` (`smt/smt.ml:1065`, `:1069`), which round toward
negative infinity for a positive divisor. So `-7 i/ 2` is `-3` when both operands are literals
and `-4` when the dividend is symbolic.

Gillian-C's division is `i/` (`Gillian-C/runtime/binops_common.gil:200`), so `x / 2 == -3`
fails for a symbolic `x` equal to `-7`.

The port divides magnitudes, where the two meanings agree, and wraps only non-negative sums.

### 1.6 A branch is dropped when the solver answers unknown

**Read.**

`Delayed.branch_on` catches `Smt.SMT_unknown`, prints "TIMED OUT ON" and vanishes the path
(`monadic/delayed.ml:58`–`:60`). A path the solver cannot decide is treated as infeasible.

### 1.7 The simplification cache is never cleared

**Measured**, in the port before its integers were bounded.

`simplification_cache` is a polymorphic `Hashtbl` whose key holds the type environment and the
path condition as lists (`engine/FOLogic/Simplifications.ml:22`). It is looked up twice per
solver check (`:330`, `:334`), filled at `:935`, and nothing empties it, so under `bulk-wpst`
it carries from one test to the next. The polymorphic hash reads a bounded prefix of a key, so
long path conditions that share a prefix share a bucket.

With unbounded integers the port made about 360,000 such checks on four Collections-C tests
where Gillian-C makes 2,600, and its `bulk-wpst` run reached 21 of 159 tests in 40 minutes.
With bounded integers the whole suite runs in 17 s.

### 1.8 The unsigned right shift is the signed one

**Read**, and **reproduced** through Gillian-C by `examples/integers/unsigned_shift_right.c`.

The concrete evaluator computes `UnsignedRightShift` with `Z.shift_right`, as it does
`SignedRightShift` (`CExprEval.ml:261`–`:264`).

### 1.9 Limits met, not defects

- **No bitwise operator or shift has a solver encoding** (`smt/smt.ml:1149`–`:1166`): a
  symbolic `&`, `|`, `^` or shift raises "Costruct not supported yet". The port stops such an
  operation with an `unsupported` error, except `&` with a literal mask `2^k - 1`.
- **`PMap`'s allocation cannot branch**: it builds the new entry with the entry's
  `instantiate`, a pure function. The port's allocation branches on a zero size, so it hides
  the map's `alloc` and adds its own.
- **`Freeable` answers every action on a freed entry with a use-after-free error.** Gillian-C
  answers `false` to `valid_pointer` there (`Gillian-C/lib/SHeapTree.ml:1196`), so the port
  overrides it.
- **The combinators have no concrete memory**: `combinators/cmemory.ml` fails on every action.
- **The transformer binaries have no bulk commands**: each passes an empty list of runners
  (`transformers/bin/t_c.ml:17`).
- **A specification whose precondition is false is reported as verified** (measured): the
  run says "Obtained 0 symbolic tests" and exits 0. In this instance a permission stated
  twice for one block makes a precondition false, so `scripts/testVerif.sh` counts that line
  as a failure.
- **The combinators' default `get_failing_constraint` raises** "Implement here"
  (`combinators/MyMonadicSMemory.ml:106`), so a memory built on them ends a run on the first
  failed `assert` over memory unless it defines its own, as this instance does.

### 1.10 A location the resolver cannot see becomes a fresh one, taken as distinct

**Measured**, in the amazon suite's `aws_cryptosdk_hdr_clear`, on `gillian-c` and on this
instance before it resolved locations by entailment.

`Delayed.resolve_loc` follows direct equalities only (`engine/FOLogic/FOSolver.ml:289`–`:293`).
Where it fails, the value reader and the map's index each allocate a fresh abstract location
and learn that the expression equals it (`Gillian-C/lib/MonadicSVal.ml:97`–`:105`,
`combinators/MyUtils.ml:140`–`:153`). Outside matching, two abstract locations are taken to be
different. So a pointer whose location the path fixes only through two list equalities gets a
second name, and once a simplification unifies the lists the path reduces to `false`.

The header predicate of `hdr_clear` destructures three allocator pointers twice: once into a
fresh pair, and once as the list element that another predicate equates with the allocator.

- On this instance every one of the predicate's 32 definitions carried the contradiction, each
  path vanished at the first call, and the procedure was reported verified (1.12).
- `gillian-c`'s paths carry it too: after the unfold, one holds a fresh location equal to a
  variable that the list equalities make the allocator's location. Its 18 paths pass because
  none of its checks unifies the lists.

The port resolves a location in three steps before it falls back to a fresh one
(`resolve_location`, `cse-memory/lib/cse_states/CseMemory.ml`):
- `Delayed.resolve_loc`, as on `gillian-c`.
- A conjunct of the path's formulas that equates the expression with a location
  (`stated_location`). An equality of two pointer values reduces to one formula, a
  conjunction, whose conjuncts are not top-level equalities, so the first step does not see
  them. This step asks the solver nothing.
- Entailment, against the locations the map holds and the path names that share a symbol
  with the expression through the path. This step finds a location that the path fixes only
  through other facts, such as the list equalities of `hdr_clear`.

Its map then finds the block by that name (`PMap.ALocImpl`, `combinators/PMap.ml:805`–`:809`);
the index check is the same `MyUtils.get_loc` (`:802`–`:803`).

`gillian-c` misses the conjuncts too. Counted in an instrumented build of it, over its own
amazon suite: `parse_edk` takes a fresh location in 154 produces, 115 of them where a conjunct
of the path equates the expression with a location, and `hdr_clear` in 139, 78 of them. With
the conjuncts read as well, 2,370 lookups get the location a conjunct states, and every
procedure's markers are as without them: 374 `s`, 4 `v` and no `f` over 42 tests.

### 1.11 An entailment asked on a false path answers no

**Read**, and **measured** in the amazon suite's `parse_edk`.

`check_entailment` returns `false` when the simplified left side holds `false`
(`engine/FOLogic/FOSolver.ml:167`–`:168`). A contradictory path entails everything, so on such
a path `Delayed.entails`, `if%ent` and `match%ent` answer no.

The answer is safe. But code that asks an entailment in order to keep a term simple takes the
general term on a dead path, and nothing ends the path. The port's wrap of an offset at the
block's boundary asked `0 <= o < 2^64` this way. On dead paths it wrote
`((o mod 2^64) + 2^64) mod 2^64`, every later check simplified hundreds of facts over that
term, and `parse_edk` passed 4 GB without an answer. The wrap now asks whether the offset can
leave the range, a satisfiability check, which a false path answers with no
(`may_leave_range`, `cse-memory/lib/cse_states/CseMemory.ml`); `parse_edk` then verifies, in 44 s on
2026-12-23.

### 1.12 A test with no path left is reported as verified

**Read**, and **measured** in `aws_cryptosdk_hdr_clear` before 1.10's change.

The verifier prints a marker for each path that reaches the end: `s`, `f`, or `v` where the
postcondition's check returns no state, which it counts as a success (`verify/Verifier.ml:500`).
A path that vanishes earlier prints nothing. When every path has vanished,
`analyse_proc_results` prints "Vanished" and returns `Ok` (`:593`–`:596`), and the run exits 0.

`hdr_clear` was reported so with all 32 of its paths gone, and so was a copy whose
postcondition was broken on purpose. `gillian-c`'s own run of `aws_cryptosdk_hdr_parse` prints
four `v` among its 214 markers.

So a run that ends in "Success" says nothing without the number of paths expected. The amazon
suite here counts a procedure as verified only when its paths are accounted for against
Gillian-C's and a broken postcondition fails (`examples/amazon/PORT.md`).

### 1.13 The matcher's retry drops the predicates it tried

**Read**, and **measured** in the amazon suite's `aws_cryptosdk_enc_ctx_deserialize`.

When a match misses a resource, the recovery picks a predicate to unfold and the match is
retried. Each retry starts from the original state with every candidate already tried removed
from it (`combinators/Abstraction.ml:581`–`:591`). Where the candidates had nothing to do with
what was missing, the state loses them.

In the measured run a loop invariant gave a local's two bytes by one predicate and the callee's
precondition asked for them by another. The recovery tried the predicates of the five other
locals first, and the call returned with none of them in the state.

### 1.14 A recovery with nothing to unfold unfolds unrelated predicates

**Read**, and **measured** in the same run.

The first recovery strategy picks a predicate that mentions the values of the missing resource
(`combinators/Abstraction.ml:462`–`:509`). The others choose by shape, for instance a predicate
whose in-parameters are all literals (`:510`–`:556`). With the locals' predicates gone (1.13),
every later miss fell to those: they unfolded the suite's recursive list predicates,
`FirstProj` 911 times and `toUtf8PairMap` 305 times, and each unfolding splits the path. A
match retries with fuel 10 (`engine/Abstraction/matching_walker.ml:780`), and the interpreter
retries a failed action with fuel 10 per path
(`engine/general_semantics/general/g_interpreter.ml:132`).

The run made 561,000 satisfiability checks in 15 minutes without leaving the first iteration
of its loop, where `gillian-c` makes 2,300 in the whole proof. With the invariant naming the
predicate the callee asks for, the procedure verifies.

### 1.15 A folded predicate without parameters is never found

**Reproduced:** `examples/findings/nullary_in_invariant.c`, on both instances. The lookup was
**read**.

`Preds.consume_pred` looks for a folded predicate with `find_pred`, a fold over the candidates
that starts from "none found, no in-parameter matched, no out matched" and keeps its
accumulator once the ins and the known outs matched are as many as are wanted
(`engine/Abstraction/Preds.ml:152`–`:176`, the test at `:159`). For a predicate with no
in-parameter and no known out, both numbers are 0 from the start. The fold returns "none
found" whatever the state holds.

The program's loop invariant holds such a predicate, `P()`, beside one with two definitions.
At the loop head the verifier reports "Missing predicate P(), and couldn't fold it": `P()` is
in the state, the lookup misses it, and folding it from its definition needs the cell that the
folded `P()` already holds. Without the two-definition predicate in the invariant the program
verifies on both instances.

The amazon suite met it in `aws_cryptosdk_hdr_parse`: its loop invariant held a two-case
permission predicate beside `any_aws_last_error()`, and 120 paths failed at the loop head.

### 1.16 A failed postcondition can be counted as a success, with no state checked

**Reproduced:** `examples/findings/infeasible_path_outcomes.c`, on both instances. The path
through the engine was **read**, and followed in verbose logs of both.

**How a failure becomes `v`.**
- A path's match against its postcondition fails.
- If one of its failed assertions does not reduce to `false` on its own, the matcher counts
  the failure as fixable (`engine/general_semantics/stateErr.ml:39`–`:46`). It then recovers
  (`engine/Abstraction/matching_walker.ml:728`–`:771`): it unfolds a predicate the state holds
  that shares the failure's values (`combinators/Abstraction.ml:1193`–`:1226`), and retries
  the match on each state the unfold gives.
- If no definition of that predicate is consistent with the state, the unfold gives no state,
  the retry runs over none (`matching_walker.ml:760`), and the match returns no result.
- `Verifier.matches` takes no result for "vacuously successful" (`verify/Verifier.ml:80`–`:97`),
  and the path counts as a success, `v` (`:459`–`:463`; 1.12).

**What such a path is.**
- It is infeasible: the state holds a predicate none of whose definitions is consistent with
  it.
- But its postcondition is never checked, and whether an infeasible path ends in `v` depends
  on the postcondition, not on the path:
  - it ends in `s` where the postcondition matches;
  - it ends in `f` where no failed assertion is fixable, for instance a wrong return value
    (`({{ "int", 1i }} == {{ "int", 0i }})` reduces to `false`), so no recovery runs.
- So an infeasible path can end in `s`, `f` or `v`, and a `v` says nothing of which
  postcondition held.

**The program.** `vanishes`, `matches` and `fails` each hold `P(#x)`, true of 1 and 2 only,
and each runs one infeasible path: the one through `is_zero`'s postcondition `#x == 0`.
- That path ends in `v`, `s` and `f` respectively.
- Both instances print `s v`, `s s` and `s f` for the three, and `s s` for `is_zero`.

**Where the contradicting fact comes from matters.** The path survives to the analysis only
where that fact is produced, as by a postcondition or an unfolding. Assuming a branch
condition instead unfolds the predicates that mention its values
(`engine/symbolic_semantics/SState.ml:1543`–`:1580`), and drops the path there. With a branch
on `x == 0` in place of the call, the program has no infeasible path.

**In the amazon suite (measured).**
- Gillian-C's 4 `v` of `aws_cryptosdk_hdr_parse` are such paths: each reads the count of
  encrypted data keys with fewer than two bytes left, which the precondition's malformed-keys
  predicate does not allow. Infeasible paths also end in `s` there: 4 of Gillian-C's 8
  successful complete-header paths.
- Gillian-C3's run of `aws_cryptosdk_hdr_parse` ends in 4 `v` too, and the short procedures'
  broken postconditions (`examples/amazon/PORT.md`) in 5 among their failures. These have not
  been traced one by one.

### 1.17 The shared map's fix names a fresh location, and nothing ties it to the index

**Reproduced:** `examples/findings/act_load.c`, run by `act` on transformers' C stack `t_c`.
At `9f4297c6` it gives no result: it reaches 3.7 GB, under a 4 GB limit, in 27 s. Gillian-C,
with a memory of its own, and this instance finish.

- **How the fix loses the index.** The map takes a fresh location for an index the path does
  not resolve, and learns that the index equals it (`combinators/MyUtils.ml:140`–`:154`,
  `combinators/PMap.ml:461`–`:470`). When the entry misses, the map lifts the entry's fix at
  that fresh location and drops the index (`combinators/PMap.ml:564`–`:566`). This instance's
  map, which finds a block by name (`PMap.ALocImpl`), checks its index with the same
  `MyUtils.get_loc` (`combinators/PMap.ml:802`–`:803`), so its fix names the fresh location in
  the same way.
- **Nothing from the failed attempt is kept.** Two layers drop the learned equality:
  - the abstraction layer every instance's memory sits under gives an error the path condition
    from before the action (`combinators/Abstraction.ml:1729`–`:1736`, `:1760`–`:1768`);
  - the symbolic state drops a failed action's branch (`engine/symbolic_semantics/SState.ml:226`–`:241`).
- **The retry repeats without end.** Bi-abduction produces the fix into the state from before
  the action and retries with the same arguments, with no bound
  (`biabduction/BiState.ml:462`–`:482`). The retried action takes another fresh location,
  misses, and gets another fix.
- **A fix cannot carry the equation.** A fix has no atom for a pure fact
  (`combinators/Fix.ml:7`–`:9`), so a stack built from the combinators cannot state that the
  index is the location.
  - Gillian-C's memory states it (`Gillian-C/lib/MonadicSMemory.ml:934`–`:937`).
  - This instance states it as a typing of the formula at `BooleanType`, which its memory turns
    back into the fact (`fix_facts`, `cse-memory/lib/cse_states/CseMemory.ml`; `get_fixes`,
    `lib/MonadicSMemory.ml`).
  - A `Pure` atom in `Fix.t`, with `PMap.get_fixes` stating that the two indices are equal,
    would be the plain form.
- **This branch, commit `406d8cc3`.**
  - Both layers keep the failing branch's state (`combinators/Abstraction.ml:1762`–`:1770`,
    `engine/symbolic_semantics/SState.ml:249`–`:265`), and a fixed action is retried from it
    (`biabduction/BiState.ml:466`–`:489`).
  - `act_load.c` on `t_c` ends in 0.07 s, but `l` gets no specification (§1.20).
  - On this instance it gives one success and two bug specifications at the default, three with
    `--full-stack` (`examples/act/PORT.md`, "The stack `act` runs on"), and on Gillian-C one
    and one.

### 1.18 A bug specification is written from the state before the failed action, and a callee's bug specification is its caller's failure

**Reproduced:** `examples/findings/act_error_state.c`, on both instances.

- **One failure from the state before the action.** The interpreter collects every error an
  action answers, from its first attempt and from every retry after a fix. It turns them into
  one failure whose state is the configuration's state before the action
  (`engine/general_semantics/general/g_interpreter.ml:1130`, `:1226`–`:1231`). The bug
  specification is written from that state (`biabduction/Abductor.ml:242`–`:254`).
- **What it loses.** The specification holds neither the fixes made during the action nor the
  condition under which each error arose. The error carries a state of its own
  (`biabduction/BiState.ml:470`–`:471`), but that lacks the condition too: the abstraction
  layer gives the error the path condition from before the action
  (`combinators/Abstraction.ml:1760`–`:1768`), and the symbolic state drops the error's branch
  (`engine/symbolic_semantics/SState.ml:241`). The interpreter does not use it either.
- **It passes up.** A callee's bug specification used at a call is a failure of the caller
  (`g_interpreter.ml:906`–`:912`).
- **On Gillian-C.** `h`'s first bug specification has any `i` as its precondition, and as its
  postcondition the state before the store `p[i] = 0`, with no condition on `i`. It says every
  `i` fails, where `h`'s success specifications have it succeed for `i` from 0 to 3. `call_h`'s
  three bug specifications are `h`'s, used at the call.
- **On this instance** a fixed action can fail: an access checks its alignment, and on the full
  stack the level a fix gives is a fresh value. So even `examples/act/table/l.c`, a single
  load, gets the bug specification "any pointer fails" at the default.
- **This branch, commit `406d8cc3`.**
  - Each error is a failure of its own, written from the state of the branch that raised it,
    with the fixes made before it (`g_interpreter.ml:1226`–`:1251`, `BiState.ml:474`–`:478`,
    and the two layers of §1.17).
  - On Gillian-C, `h`'s first bug specification has the store's overrun condition
    `(i < -8) or (3 < i)` in its postcondition, and so is true. `call_h`'s that uses it has
    the same condition. `h`'s second and third, which fail after the store, are unchanged.
  - On this instance, `table/l.c` gets one bug specification per check that fails:
    `! (o mod 4 == 0)`, whose precondition holds the block's bound, and `p == NULL`; with
    `--full-stack`, the first holds the permission instead, with `1 <= q`, and `q < 1` is
    beside them.
  - `examples/act/PORT.md` (F6) counts the kinds.

### 1.19 The anti-frame branches without the path's facts

**Reproduced:** `examples/findings/act_load_at_index.c`, on both instances.

- **The anti-frame knows nothing of the path.** It is the state a specification's precondition
  is made from, a state of its own that starts empty (`biabduction/BiState.ml:22`–`:23`). Each
  fix is produced into it as into the main state, but with none of the main path's facts
  (`:477`–`:481`).
- **So it can take a branch the path excludes.** Where producing a fix branches, each branch
  with the one main state is a result, and so a specification, whose precondition contradicts
  its postcondition.
- **On Gillian-C**, at the default, `k` gets 100 success specifications. For 64 of them the
  facts of the pre- and postcondition together are unsatisfiable (z3). One precondition has
  `4 * i >= 4` and its postcondition `i == 0`.
- **On this instance** `k` gets 64, 48 of them so. The offset wrap of `examples/act/PORT.md`
  (F2) adds branches.
- **This branch, commit `406d8cc3`, does not change it.**
  - **Gillian-C:** `k` gets 20 success specifications, and 16 of them contradict.
    - 12 are found by z3.
    - In 4 more the precondition holds `i == {{ "int", 0i }}` while the postcondition keeps
      `i`'s variable away from 0. That is a fact inside a list, which the z3 test does not see.
  - **This instance:** `k` gets 16, 12 of them so (z3).
  - **`examples/act` on this instance**, with `--full-stack`: 40 specifications contradict at
    `--bi-unroll` 2 (`PORT.md` F3).
  - **Bug specifications:** this instance's `act` runs of `examples/act` at 1 and 2, with
    `--full-stack`, give 280 classes, and 16 of them have no input that fails them. Each one's
    pre and post are satisfiable apart and not together.

### 1.20 A fix is applied without what the failed attempt learned

**Reproduced:** `examples/findings/act_load_at_index.c`, on both instances.

- **The fix starts from before the attempt.** A failed attempt's path condition is dropped
  (`combinators/Abstraction.ml:1760`–`:1768`, `engine/symbolic_semantics/SState.ml:241`), and
  the fix is produced into the state from before the action
  (`biabduction/BiState.ml:477`–`:482`).
- **Paths repeat.** Where an action branches before it misses, it misses on several branches
  with the same miss. Each miss is fixed separately, from the same earlier state, and each
  retry branches again, so every path below the action runs once per miss.
- **In `k`**, the second load's window lies on either side of the integer the first load's fix
  gave, and misses on both sides. At the default, 74 of Gillian-C's 100 success specifications
  for `k` are equal to another up to a renaming of variables, and 31 of this instance's 64.
- **This branch, commit `406d8cc3`,** retries a fixed action from the state of the branch that
  missed, as CSE's `BIE_miss` does (§1.17's three places).
  - **`k`:** Gillian-C gives 20 success specifications, none equal to another, and this
    instance 16, none equal to another.
  - **`act_load.c` on `t_c` ends.** The path keeps the equation of §1.17, so the retried action
    resolves the index to the entry the fix produced.
  - **But `l` gets no specification.** The anti-frame receives the fix without the equation
    (§1.19), so the precondition holds the block at a location that nothing ties to `p`.
    Its matching plan cannot be built (`engine/Abstraction/MP.ml:171`, `:1050`–`:1056`): "When
    trying to build an MP for l, I died!".
  - `l`'s other test, `p` null, gives a bug specification.
  - A `Pure` atom in `Fix.t` (§1.17), or an anti-frame that receives the path's facts, would
    give `l` a specification.

### 1.21 Only an action's first result raises the fork count

**Reproduced:** `examples/findings/act_first_result.c`, on both instances.

- **Only the first result counts.** When an action has several successful results, the
  interpreter raises the fork count of the first result's path only, and the others keep the
  count from before the action (`engine/general_semantics/general/g_interpreter.ml:1146`–`:1162`).
  A `goto` with both sides open raises both (`:1403`–`:1406`).
- **At the default the first result is dropped.** `act` bounds the count by `--bi-unroll`, 1 by
  default (`command_line/act_console.ml:124`), and drops a path past it
  (`g_interpreter.ml:2240`–`:2269`). So at the default an action's first result never gives a
  specification, and the others may.
- **In `k`** the load has two fixes, a pointer and null, so two results. On Gillian-C, at the
  default only the null result's path gives a specification; at `--bi-unroll 2` the pointer's
  does too.
- **This branch, commit `406d8cc3`, does not change it, and it now costs specifications.**
  Under upstream's engine an action's results have copies (§1.20), and a copy survives the drop.
  On this branch there is one, and it is dropped.
  - **Gillian-C:** `act_load_at_index.c`'s `k` loses its `i == -1` specification at the
    default, and gives it at `--bi-unroll` 2.
  - **This instance:**

    | program | procedure | dropped at | specifications | given at |
    | --- | --- | --- | --- | --- |
    | `examples/findings/act_load_at_index.c` | `k` | 1 | 1 | 2 |
    | `examples/act/table/d2.c` | `k` | 1 | 1 | 2 |
    | `examples/act/table/d2.c` | `k` | 2 | 1 | 3 |
    | `examples/act/sll.c` | `listCopy` | 2 | 1 | 3 |
    | `examples/act/bst.c` | `d_find_min` | 2 | 1 | 3 |
    | `examples/act/kvmap.c` | `b_get`, `b_put` | 2 | 1 each | 3 |
    | `examples/act/priQ.c` | `b_insert` | 2 | 1 | 3 |

### 1.22 A concrete run that fails an assertion cannot be printed

**Reproduced:** `examples/findings/concrete_failed_assert.c`, on both instances.

`exec --debug` prints a failed run's errors through the concrete state's `pp_err`, which prints
a memory error and raises on any other (`engine/concrete_semantics/CState.ml:175`–`:181`). A
failed GIL `assert` is such an error: the program reads through an integer, the runtime's load
asserts that its argument is a pointer (Gillian-C's `runtime/internals.gil:12`, `i__loadv`),
and the run ends in "Concrete printer: non-memory and non-type error", exit 125. Without
`--debug` it exits 1. A `fail` the runtime reaches (`free` of an interior pointer) is printed.

- **This branch, commit `2e7ba530`, repairs it** in `engine/concrete_semantics/CState.ml`: the
  concrete state prints its errors as the symbolic one does. The run ends with "Pure assertion
  failed: false", exit 1.

### 1.23 The concrete evaluator's type error ends the run as an internal error

**Reproduced:** `examples/concrete/undefined_load.c`, on both instances.

The program loads an `int` nobody stored, which reads `undefined`, and compares it with 0. The
runtime's comparison tests the operands' type tags with `l-nth(v1, 0i) = "int"` before it
decides, and fails with "Cannot compare non-comparable values" when neither case applies
(Gillian-C's `runtime/binops_archi64_all_exec.gil:57`). Concretely `l-nth` of `undefined` raises
`TypeError` in the evaluator (`engine/concrete_semantics/CExprEval.ml:220`), which no one
catches, so the run stops with an internal error, exit 125, where the symbolic run of the same
comparison reaches the runtime's `fail`. `Gillian-C/examples/symbolic/bug_examples/array_oob.c`,
which reads an uninitialised local, stops the same way under `exec`.

### 1.24 A concrete run that ends with no result is an internal error

**Reproduced:** `examples/findings/concrete_false_assume.c`, on this instance (Gillian-C does
not link it, 2.19).

A false GIL `assume` ends the path it is on, and a concrete run has one path, so the run ends
with no result. The concrete console asserts that a run has exactly one
(`command_line/c_interpreter_console.ml:22`, `valid_concrete_result`), so `exec` stops with
"Assertion failed", an internal error, exit 125, with or without `--debug` (which prints an
empty final state first). Symbolic testing of the same program ends the path and succeeds.

### 1.25 A test the path condition already decides goes to the solver

**Measured**, on this instance's `examples/act` programs.

- **The monad asks.** `Delayed.branch_on` asks `FOSolver.sat` whether the guard is satisfiable,
  then whether its negation is (`monadic/delayed.ml:46`, `:52`). `Delayed.if_sure` asks
  `FOSolver.check_entailment` (`:71`), and `Delayed.check_sat` asks `FOSolver.sat` (`:115`).
  Both reduce the formula against the path's facts first, and answer without the solver only
  when the reduction gives a literal (`monadic/FOSolver.ml:47`–`:54`,
  `engine/FOLogic/FOSolver.ml:108`–`:114`).
- **The reduction decides few of them.** It consults the facts in particular shapes only: a
  comparison whose converse is a fact, and the operands of `&&` and `||`
  (`engine/FOLogic/Reduction.ml:2016`–`:2035`, `:2197`–`:2221`). A guard that is itself a fact,
  an equality for instance, reduces to itself. So the solver is asked whether it is
  satisfiable, and whether its negation is, on a path that holds it.
- **This instance** skips the questions such a fact answers by itself
  (`cse-memory/lib/cse_states/Fast.ml`; `examples/act/PORT.md`, "Tests the path condition already
  decides"). A branch on a held guard still asks whether the guard is satisfiable, so the
  questions it skips are fewer than the tests a fact decides.
- **How many.** On the six programs of `examples/act` at `--bi-unroll 3`, on 2026-12-23, the
  skips save 644 of the 11,724 questions on the full stack (5.5%), and between 1.1% and 6.4%
  in the five configurations of `examples/act/PORT.md`'s table: the most with no flag, the
  least on the full stack with all three flags. Over the instance's test scripts and the
  amazon suite, a build that also put each skipped test to the monad found the monad's answer
  in all 10,613.

### 1.26 A consume that branches gives every branch the outs of its last branch

**Read**, and **measured** in the amazon suite's `aws_cryptosdk_enc_ctx_deserialize` with
Gillian-C's loop invariant.

- `consume_core_pred_step` checks each branch that a core predicate's consumer returns with
  `match_ins_outs_lists`, against the one substitution it was given
  (`engine/Abstraction/matching_walker.ml:533`–`:538`). That function writes the branch's outs
  into it (`SESubst.put`, `:362`), so each branch overwrites the one before.
- `match_mp'` then continues every branch with that substitution: in over-approximation each
  with a copy of it (`:664`–`:685`, the copy at `:676`), in under-approximation the first with
  it and the others with copies (`:688`–`:696`). Every branch goes on with the last branch's
  outs.
- In over-approximation every branch has to match, so one that the wrong outs make fail fails
  the match.

In the measured run the loop invariant gives the local `length` as
`ARRAY(#lengthPtr, int16, 1, [ #trash ])`. The callee `aws_byte_cursor_read_be16` asks for
`writable_memory(&length, 2, _)`, whose fold consumes two `char` elements over the one `int16`
element.
- On this instance that consume branches on whether `#trash` is undefined, since an array's
  element may be (`cse-memory/lib/cse_states/Node.ml`, `branch_undef`). One branch gets two
  undefined bytes, the other the two bytes of `#trash`.
- Both branches match, but both fold `writable_memory` with the second branch's bytes.
- On the first branch those bytes type `#trash` as an integer, so its path condition
  `#trash == undefined` reduces to false. The entailment asked there answers no (1.11), the
  equation of the bytes with themselves.
- The match fails at the call in every iteration, the recovery takes over (1.13, 1.14), and 10
  of the procedure's paths fail.

Gillian-C's memory gives one branch there, so Gillian-C does not meet it.

- **This branch repairs it** in `engine/Abstraction/matching_walker.ml`.
  - `consume_core_pred_step` gives each successful branch of the consume a substitution of its
    own: the first branch the one it was given, each other a copy taken before any branch
    learns its outs.
  - `match_mp'` continues each branch with its own substitution.
  - The single-assertion match the engine exports (`match_assertion`, `match_assertion_safely`)
    keeps one shared substitution.
  - `examples/verification/checks/branch_outs.c` fails with upstream's matcher and passes with
    this one.
  - The measured run above verifies, with 38 paths over the procedure's three specifications
    (`examples/amazon/PORT.md`, cause 2).
- **Bi-abduction's matcher has the same shape**: **read**, not reproduced. This branch leaves
  it as upstream.
  - `BiState.match_` asks the state's `match_assertion` with one substitution
    (`biabduction/BiState.ml:225`), and copies the substitution for each result only afterwards
    (`:234`–`:240`, the copy at `:238`). So each branch of a consume goes on with the last
    branch's outs, as in `match_mp'`.
  - The state interface's `match_assertion` returns states and no substitution
    (`engine/general_semantics/state.ml:139`), so the repair above does not reach it.
  - Counted in an instrumented build, no consume with several successful branches occurs in
    this instance's `testACT.sh --all`, with no other flag, with `--cuts` or with
    `--full-stack`.

### 1.27 `verify` does not ask for a predicate's facts where it folds by itself

**Reproduced:** `examples/findings/fact_not_asked.c` under `verify`, on both instances: it proves
`ret == int(7)` of a function that returns its argument.

What a predicate states after `facts:` is assumed wherever the predicate is unfolded or produced.
A `fold` in a function's body asks for it. The matcher does not when it folds a predicate on its
own, to establish a postcondition for one. So a fact that does not follow from the definition goes
unnoticed there, and what rests on it can be false. In the examples only the AWS one has facts.

### 1.28 `0.0` and `-0.0` are one number

**Reproduced:** `examples/findings/signed_zero.c` under `verify`, on both instances: it proves
`ret == int(0)` of a function that returns 1 when it is compiled.

The engine's equality on two numbers is `Stdlib.compare` (`GIL_Syntax/Literal.ml:24`) or OCaml's
`=` (`engine/FOLogic/Reduction.ml:1896`), and a number is a rational to the solver
(`smt/smt.ml:1005`). Each takes `0.0` for `-0.0`, which C's `==` does too. But a logical variable
stands for one value, and a specification that names one twice accepts the two zeros for it. What
is proved from there holds of one value: that 1 divided by it is one infinity, or that it has one
list of bytes. A NaN is no rational either, and is not equal to itself under OCaml's `=`.

- **This instance's memory** asks for the same bits where the pieces of a float are put together
  (`cse-memory/lib/cse_states/Node.ml`, `same_bytes`), so a program does not make one zero of
  the two. A specification still can, as above. For the same reason `ZEROS` is not claimed of a
  float (`run_conditions`): a path that says `x == 0.0` does not say that the bytes of `x` are
  zero.

## 2. Gillian-C

### 2.1 Its integers are unbounded

**Reproduced:** `input_range.c`, `cast_unsigned_char.c`, `unsigned_add_wraps.c`.

- `symb_int` gives a fresh variable assumed only to have GIL type `Int` (`make_symb_gen`,
  `lib/gilgen.ml:335`).
- `i__binop_add` returns the sum (`runtime/binops_archi64_all_exec.gil:6`).
- The narrowing casts return their argument (`i__unop_cast8unsigned`,
  `runtime/unops_common.gil:138`), and `i__unop_intoflong` changes only the tag (`:12`).
- A load returns what was stored.
- The one range it states is `[0, 255]` at `int8unsigned` (`lib/MonadicSVal.ml:79`).

A range is the test writer's to `ASSUME`, as the header's `FRESH_UINT` does
(`includes/gillian-c/gillian-c.h:9`). Where a test does not, the run covers values no C
integer has, and misses the wrap of those it has.

**A consequence, measured:** Collections-C's `gillian-compcert/normal/pqueue/pqueue_test_pop.c`
(`GillianPlatform/collections-c-for-gillian`) passes on `gillian-c` and is wrong. Its
comparators return `a - b` (`:10`, `:16`) and it admits any `a > c > b`. At `a = 1`,
`b = -2147483648`, `c = 0` the difference `1 - b` overflows, the comparator's sign is wrong and
the first `pop` does not return `&a`. `gillian-c3` answers with those values. The test compiled
with gcc 16.2 and given them fails the same assertion at `-O0` and at `-O2 -fwrapv`, and aborts
under `-ftrapv`.

**In verification, measured:** two specifications of `Gillian-C/examples/verification` hold
only of unbounded integers, and `gillian-c` verifies them. `gillian-c3` fails each without a
bound in its precondition and verifies it with one (`examples/verification/README.md`, edits
1 and 2).

- `sll.c`'s `listLength` returns `1 + listLength(x->next)` as an `int`, and is specified to
  return the length of any list. The sum wraps at `INT_MAX`.
- `vector.c`'s `vector_new_capacity` allocates `sizeof(int) * capacity` bytes for any
  capacity. The product wraps at 64 bits, and the buffer is then smaller than specified.

A third, smaller case: `examples/verification/checks/store_300_is_44.c` stores
`(unsigned char)300` and states that the byte then holds 44. Without its `PERM` conjunct,
which Gillian-C's logic does not have, `gillian-c` rejects it, and verifies it with 300 in
place of 44.

### 2.2 Literals and `switch` labels lose their sign

**Reproduced:** `literal_high_bit.c`, `literal_long.c`, `switch_negative_label.c`.

A literal goes through CompCert's unsigned `intval` and OCaml's 63-bit `int`
(`lib/valueTranslation.ml:10`, `:62`). `0x80000000` is positive, and a `long` literal from
`2^62` up changes sign. A `switch` label is unsigned and is compared with the guard's value,
so `case -1:` never matches.

### 2.3 A 16-bit initialised global names an unknown chunk

**Reproduced:** `global_short.c`.

`runtime/global_environment_common.gil:91` writes `"int16unsinged"`.

### 2.4 Division

**Reproduced:** `division_by_zero.c`, `division_overflow.c`, `division_negative.c`.

- The zero test of `i__binop_div` (`runtime/binops_common.gil:199`) is the line after a
  two-way `goto` neither of whose targets it is, so it never runs. A zero divisor reaches
  OCaml's `Division_by_zero`.
- `INT_MIN / -1` gives `2147483648`, and the run goes on.
- A symbolic negative dividend rounds the wrong way (1.5).

### 2.5 Unsigned operations work on the signed value

**Reproduced:** `unsigned_compare.c`, `unsigned_shift_right.c`.

`i__binop_cmpu_le` and its siblings compare the two integers as they are, so `-1`, which is
`UINT_MAX` once converted, is below 5. The unsigned right shift is 1.8.

### 2.6 Operators that are not translated

**Reproduced:** `unsigned_less_than.c`, `unsigned_division.c`, `long_division.c`,
`complement_and_long_compare.c`.

The unsigned `<` and `>=`, unsigned division on `int`, `%` on `long` and `~` end the run with
an internal error (`lib/gilgen.ml:58`, `:131`).

**Floats, measured** on 2026-12-02, each operator in a function of its own, so that nothing
is folded at compile time. On both instances:
- a `float` (`single`) has `+`, `-`, `*`, `<=` and `>=`; `/`, `<`, `>`, `==`, `!=` and unary
  `-` end the run with an internal error ("Binop isn't handled yet, cannot translate : /s",
  "Unhandled unary operator : -s");
- a `double` has `+` and `/`; `-`, `*`, every comparison and unary `-` end it the same way;
- the conversions between `float` and `double`, from `int` to either, and from either to `int`,
  `long` and `unsigned long` are translated.

On Gillian-C only, the conversions to `unsigned` and from `long` and `unsigned` are not
translated either (`intuofsingle`, `intuoffloat`, `longuoffloat`, `floatoflong`,
`singleoflong`); this instance translates them (§11.5 of `bot_theories/GILLIAN_PORT.md`).
`examples/concrete/pass/floats.c` checks what both compile. `volatile` locals are refused in
any mode ("Cannot compile builtin function builtin volatile store").

### 2.7 `SIZE_MAX` is the 32-bit one

**Read.** `includes/gillian-c/gillian-c.h:7` defines it as `4294967295LU`, on a 64-bit
architecture.

**A consequence, measured:** `Gillian-C/examples/verification/array.c` verifies on `gillian-c`
and its `push` overflows. The guard `SIZE_MAX / 2 - 1 < ar->capacity` (`:44`) is meant to stop
a capacity whose double overflows. With the real `SIZE_MAX` it lets through capacities up to
`2^63 - 2`, whose doubled byte size `capacity * 2 * sizeof(int)` wraps at 64 bits, so `malloc`
and `memcpy` get wrapped sizes and the store after them is out of bounds. With the header's
32-bit value the guard stops below `2^31`, which hides it. On `gillian-c3`,
`examples/verification/array.c` without the capacity bound of its `push` fails at that store
(`examples/verification/README.md`, edit 5).

### 2.8 The float generators assume an integer

**Read.** `make_symb_gen` assumes GIL type `Int` for `symb_float` and `symb_single` as well
(`lib/gilgen.ml:340`).

### 2.9 The merge of zeros before an array swaps its two sizes

**Read.** `lib/SHeapTree.ml:310`–`:317`: in the case `Zeros, Array`, the zeros take the
array's count and the array the zeros'. The case `Array, Zeros` above it is right.

### 2.10 A clause of `decode` compares two booleans

**Read.** `lib/SHeapTree.ml:416`:

```ocaml
when Chunk.size c < Chunk.size chunk == SVArr.sure_is_all_zeros values
```

parses as `(size c < size chunk) == all_zeros`. It holds, and the read answers zero, for an
array that is not known to be all zeros read at a chunk no wider than its own.

### 2.11 A global holds no bound

**Read.** `i__glob_set_var` zeroes a global with `mem_setZeros`, which produces a zeros node
and sets no bounds (`prod_simple_mem_val`, `lib/SHeapTree.ml:1360`), so an access past the end
of a global is not an error. The port allocates a global, which gives it its bound.

### 2.12 `float(..)` in a points-to is a 4-byte float

**Read.** `p -> float(e)` compiles to a `single` at `float32` of size 4
(`lib/gil_logic_gen.ml:456`, `:501`), where a C `double` is 8 bytes at `float64`, and where
`ARRAY`'s `float` is `float64` (`lib/annot_parser.mly:351`).

### 2.13 No access checks its alignment

**Read.** The alignment test of a load and of a store is commented out
(`lib/SHeapTree.ml:1412`–`:1413`, `:1431`). The port keeps the test, so a points-to in its
logic states that its pointer is aligned.

### 2.14 Its memory is big-endian, and the amazon suite depends on it

**Read**, and **measured** on `examples/amazon`.

An integer read out of a byte array takes the first byte as the most significant, whatever
the target's byte order (`decode_bytes_to_unsigned_int`, `lib/SHeapTree.ml:321`–`:335`, under
"FIXME: This assumes big endian").

`examples/amazon/base.h:7`–`:8` defines `aws_ntoh16` and `aws_ntoh32` as the identity, and the
suite's postconditions state big-endian values, for instance `#b0 * 256 + #b1` for
`aws_byte_cursor_read_be16`. The two agree only because the memory reads big-endian. On a
little-endian memory the same code and specifications fail, so `gillian-c3` verifies the suite
with `--big-endian` (`examples/amazon/PORT.md`).

### 2.15 A `char` array is proved over memory that holds pointers

**Measured** on `examples/amazon`, and **read**.

The suite's lemma `array_list_content_pref_is_array` (`examples/amazon/array_list.c:29`)
concludes `ARRAY(#data, char, #size, #something)` from a list of encrypted-data-key
structures, each of which holds pointers. `gillian-c` checks its proof and reports success.

Gillian-C also learns `[0, 255]` of each element of a `char` array it produces or reads
(`SVArr.learn_chunk`, `lib/MonadicSVal.ml:373`; `lib/SHeapTree.ml:483`, `:891`). What the
lemma's `#something` is over the pointers' cells was not traced.

In this instance a `char` array describes a pointer's bytes only where its list is written out as
the pointer's fragments (`examples/verification/README.md`), so the lemma is false and its proof
fails. Only the proof of one other lemma applies it, and no procedure does
(`examples/amazon/PORT.md`).

### 2.16 Its concrete memory runs no program with a global

**Reproduced:** `examples/concrete/store_to_string_literal.c` and
`examples/concrete/pass/globals.c`, on `gillian-c`.

`i__initialize_genv` sets up each global, string literals included, with `mem_setZeros`
(`runtime/global_environment_common.gil:4`), which the concrete memory refuses
(`lib/CMemory.ml:154`: "cannot execute set_zeros in concrete memory"), so every such program
stops before `main`, exit 125. None of `examples/concrete`'s six has a global. This instance's
concrete memory allocates a global as its symbolic memory does, and runs them.

A pointer to a function stored in memory stops it too (`examples/concrete/pass/
function_pointers.c`, which keeps two in an array: "int_of_string"): a stored pointer crosses
into CompCert's memory with its block read off the location's name (`block_of_loc_name`,
`lib/valueTranslation.ml:50`), and a function's location, `$loc_<name>`, has no number.

### 2.17 A global initialised with an address fails in every mode

**Reproduced:** `examples/findings/global_address_init.c`, on both instances.

Gillian-C's `i__store_init_data` calls `i__store_init_addrof` with the symbol and the offset
only, where it takes the block and the offset to store at as well, and then falls through to the
numeric case (`runtime/global_environment_common.gil:43`, `:109`). `i__store_init_addrof` asks
the action `genv_getsymbol`, which no memory answers: `gillian-c wpst` and `verify` stop with
"Unkown Global Env Action : getsymbol", and `gillian-c exec` stops earlier, at 2.16. The size
`i__init_data_size` gives the same item calls `i__size_ptr()`, which names no function (`:71`);
no run reaches it.

In this instance the compiler puts the symbol's location in the initialiser's data, renamed with
the symbol where the symbol has file scope, as a procedure's references are (`gil_init_data` in
`lib/valueTranslation.ml`, `mangle_cmd` in `lib/cParserAndCompiler.ml`), and the runtime stores
the pointer at the global's block and offset, goes on to the next item, and sizes the item with
`i__ptr_size`. The program returns 0 under `exec` and `wpst`.
`examples/concrete/pass/global_addresses.c` checks the forms (a global, an array's element, a
string literal, a function, a `static`, pointer fields of a struct, an array of pointers), and
`examples/verification/checks/global_address.c` verifies a `main` that reads through one.

### 2.18 `memcpy` returns a pointer only in its concrete memory

**Reproduced:** `examples/findings/memcpy_value.c`, on Gillian-C.

Its runtime's `memcpy` and `memmove` return what the action `move` returns
(`runtime/stdlib_archi64.gil:54`, `:60`). Its concrete memory returns the destination,
`[loc; ofs]`, a pointer's shape (`lib/CMemory.ml:73`); its symbolic memory returns nothing
(`lib/MonadicSMemory.ml:497`). A program that uses the value `memcpy` returns passes
`gillian-c exec` and fails `gillian-c wpst`, where the runtime's load is handed an empty list.

This instance's memories return nothing from the move, as CSE's move does, and its runtime's
`memcpy` and `memmove` return their first argument: the program returns 0 under `exec` and
`wpst` (`examples/concrete/pass/memory_functions.c` checks both functions).

### 2.19 `ASSERT` and `ASSUME` do not link in a concrete run

**Reproduced:** any program in `examples/integers/` that calls them, on Gillian-C.

`ASSERT` and `ASSUME` are declared in the header and compiled to GIL `assert` and `assume` in
every mode (`lib/gilgen.ml:517`–`:528`), but Gillian-C drops them from the symbols to resolve
only in symbolic testing and verification (`is_gil_func`, `lib/gilgen.ml:890`). So `gillian-c
exec` refuses every program that calls them: "undefined reference to 'ASSERT'",
`Linker_error`, exit 125. `act` refuses them the same way.

This instance drops them in concrete runs too (`is_gil_func` in its `lib/gilgen.ml`), and leaves
`act` as Gillian-C has it. The three programs of `examples/integers` with no symbolic input,
`global_short.c`, `literal_high_bit.c` and `literal_long.c`, return 0 under `exec` and `wpst`
(`scripts/testConcrete.sh`). A false `ASSERT` fails the run, exit 1, and `--debug` prints its
error on this branch (1.22); a false `ASSUME` leaves the run with no result, which the console
stops on (1.24).

### 2.20 A read just before a block reads the size `malloc` stored

**Reproduced:** `examples/concrete/wrapped_offset.c`, on both instances.

Gillian-C's `malloc` allocates `[-8, sz)` and stores the size at `-8`
(`runtime/stdlib_archi64.gil:12`), so the 8 bytes before the pointer it returns are owned and
defined. `*(p - 1)` reads the size's top byte: `gillian-c exec` returns 0. This instance's
`malloc` allocates `[0, sz)`, and the offset `-1` is `2^64 - 1` (2.28), so the read is out of
bounds.

### 2.21 A `float` crosses into its concrete memory as a `double`

**Reproduced:** `examples/findings/float_store_load.c`, on both instances.

A `single` is made into CompCert's `Vsingle` with the converter for doubles
(`coqfloat_of_camlfloat`, `lib/valueTranslation.ml:43`; `:39` does the same for a `float`, where
it is right), so the memory stores the wrong bits, and `2.5f` is read back as
`1.86264514923e-09`. `gillian-c exec` returns 1 on the program, at `3 * q[1] != 7`; C and this
instance return 0. Symbolic testing is not affected, since the symbolic memory keeps the value.

### 2.22 `strlen` counts with a float

**Reproduced:** `examples/concrete/pass/strlen.c` under `wpst`, and
`examples/findings/rand_value.c` under `exec` and `wpst`, on Gillian-C.

Gillian-C's runtime's `i__strlen` increments its counter with `i i+ 1`, whose `1` is the number
`1.`, not the integer `1i` (`runtime/internal_string.gil:30`). So `strlen` of a non-empty string
fails at its first increment: "Couldn't reduce (0i i+ 1.)" under `wpst`, and "Expected integer,
got 1." under `exec` (an internal error, exit 125, 1.23) where `exec` gets that far: a string
literal stops it earlier (2.16). The same slip is in `rand`, which gives an `int` holding the
number `m_floor($$random * 32768)` (`runtime/stdlib_archi64.gil:76`), so the first integer
operation on it fails: "Expected integer, got 19132." under `exec` and `wpst`.

This instance's runtime counts with `1i`, and makes `rand`'s value an integer with `as_int`:
both programs return 0 under `exec` and `wpst`. The same slip in its 32-bit files, which a
64-bit build does not load, is fixed with them: an `int` built from `0` in
`binops_archi32_bi_exec.gil` and four offsets `0` in `logic_archi32.gil`.

### 2.23 `float` arithmetic is done in double precision

**Reproduced:** `examples/concrete/differs/float_single.c`, on both instances.

The runtime's `float` operations compute on GIL numbers, which are doubles, and never round
to single precision (`i__binop_addfs`, `runtime/binops_common.gil:306`). `16777216.0f + 1.0f`
is `16777217` there, where C gives `16777216.0f`. The program returns 1 under `exec` and
`wpst`, on both instances; C returns 0.

### 2.24 A `float` read over integer bytes

**Reproduced:** `examples/concrete/pass/float_from_calloc.c`, `pass/float_zeroed.c` and
`differs/float_from_int_bytes.c`, on both instances.

Zeros are stored as integer bytes: by `calloc`, by `memset`, and by `memcpy` from an integer.
Gillian-C's concrete memory is CompCert's, which decodes a `float` from whatever bytes are
stored: the three programs return 0 under `gillian-c exec`, as in C. `gillian-c wpst` reads a
`float` as 0 over `calloc`'s and `memset`'s zeros, and as `undefined` where `memcpy` copied an
`int` 0 or a `long` 0 in (`float_zeroed.c`'s second and third checks; not traced) and over the
`int` 1 of `float_from_int_bytes.c`.

This instance's memories read a `float` at its chunk as the float stored there, as 0.0 over a
window whose bytes are all the integer zero however they were stored, and as `undefined` over
anything else (`load_read` in `cse-memory/lib/cse_states/Node.ml`, `float_load` in
`cse-memory/lib/cse_concrete/CompactNode.ml`; `examples/concrete/PORT.md`). `float_from_calloc.c`
and `float_zeroed.c` return 0 under `exec` and `wpst`. `float_from_int_bytes.c`, whose float C
defines (about `1.4e-45`), stops at the multiplication after the read: `wpst` fails in
`i__binop_mulfs` ("Couldn't reduce l-nth(undefined, 0i)"), and `exec` with the evaluator's
`TypeError` (1.23). It is this instance's choice, not Gillian-C's defect.

### 2.25 Gillian-C on the concrete examples

**Measured** on 2026-12-10: `gillian-c exec --debug` on the programs of
`examples/concrete/pass` and `differs`, which return 0 in C, and on which this instance returns
0 under `exec` and `wpst` but for the two of `differs`.

| program | `gillian-c exec` |
| --- | --- |
| `pass/pointers.c` | returns 0 |
| `pass/int_arith.c` | returns 2 (§2.1) |
| `pass/int_div.c`, `int_shift.c`, `int_bitwise.c`, `int_unary_casts.c` | internal error: an operator it does not translate (§2.6) |
| `pass/floats.c` | internal error: `floatoflong` (§2.6) |
| `pass/globals.c`, `memory_functions.c`, `strlen.c`, `global_addresses.c` | stops: `set_zeros` (§2.16) |
| `pass/function_pointers.c` | stops: `int_of_string` (§2.16) |
| `pass/float_from_calloc.c`, `float_zeroed.c` | returns 0, as this instance (§2.24) |
| `pass/address_wraps.c`, `calloc_sizes.c` (run on 2026-12-25) | internal error: `Z.Overflow` |
| `pass/strcmp.c` (run on 2026-12-25) | stops: `set_zeros` (§2.16) |
| `differs/float_single.c` | returns 1, as this instance (§2.23) |
| `differs/float_from_int_bytes.c` | returns 0, where this instance stops (§2.24) |

`gillian-c wpst` fails `pass/memory_functions.c`, comparing an `undefined` with `'a'`: a
`char` read after `memcpy` from a string literal into a local array. Not traced.

### 2.26 An eight-byte load through a pointer loaded from memory does not compile

**Reproduced:** `examples/findings/global_pointer_load.c`, on both instances.

The compiler chooses the chunk of an eight-byte load by the shape of its address, so as to load
a pointer at `ptr` (`to_gil_chunk_h`, `lib/gilgen.ml:224`): it knows an address that is a
variable, an address taken, or a binary operation, and fails with "Unexpected expression" on any
other. An address loaded from memory is another: `*pl` where `pl` is a global `long *`, or
`*pp` where `pp` is a global `int **`. `exec` and `wpst` stop at compile time, an internal
error, exit 125. Through a local whose address is not taken, which is a variable, the same
reads compile.

### 2.27 In bi-abduction, `==` between two pointers is false

**Reproduced:** `examples/findings/act_ptr_eq_same.c`, `act_ptr_ne_same.c` and
`act_ptr_eq_args.c` (at `--bi-unroll 2`), on Gillian-C; `act_ptr_eq_offsets.c`,
`act_ptr_eq_blocks.c` and `act_ptr_eq_null.c` beside them.

Gillian-C's bi-abduction runtime computes `==` between two pointers as "the same block and the
same offset", and then falls through into the next label, which overwrites the answer with 0
(`i__binop_cmplu_eq`, `runtime/binops_archi64_bi_exec.gil:71`–`:72`; `i__binop_cmpu_eq` of the
32-bit file the same). So under `act` two pointers are never equal: `same()`, which compares
two pointers to one cell, has the specification `ret == 0` where C returns 1, and `!=` gives 1.
Over two pointer arguments at `--bi-unroll 2`, one of the five specifications has the two
pointers equal on its path and `ret == 0` in its postcondition, a result no run has. The other
modes load `binops_archi64_non_bi.gil`, whose `i__binop_cmplu_eq` returns.

This instance's bi-abduction runtime returns the comparison: `same()` has `ret == 1`,
`ne_same()` `ret == 0`, and the arguments' specification with the two equal `ret == 1`. Two pointers into one block
at different offsets, into two blocks, and a pointer against `NULL` give 0 on both instances.
One program of `examples/act` compares two pointers, `table/link.c`.

The bi-abduction file answers other comparisons differently from the non-bi file, and is left
as Gillian-C has it:
- `==` of a pointer and an integer is 0 for any integer. The non-bi file answers 0 only for
  the integer 0 and a weakly valid pointer, and fails on any other, as CompCert leaves the
  comparison undefined.
- `==` of two pointers asks nothing of the memory. The non-bi file fails unless both are weakly
  valid (one block) or valid (two blocks).
- `<`, `<=`, `>` and `>=` of two pointers into one block compare their offsets, where the
  non-bi file first fails unless both are weakly valid; the file's first comment gives the
  reason, to give meaning to comparing freed pointers. Into two blocks, both files fail.

### 2.28 A moved pointer keeps an offset outside `[0, 2^64)`

**Reproduced:** `examples/act/table/link.c` and `examples/verification/checks/address_moved_twice.c`,
on this instance with Gillian-C's three lines; on Gillian-C, **read**.

Gillian-C's runtime moves a pointer by adding to its offset or subtracting from it
(`i__binop_addl` and `i__binop_subl`, `runtime/binops_archi64_all_exec.gil:18`, `:22` and `:35`)
and leaves the result as it is. CompCert's `Val.addl` and `Val.subl` reduce it modulo `2^64`
(`Ptrofs`). So a pointer moved by `2^63` twice is not equal to itself, and the two ways to a
pointer, computed again or stored and read back, need not agree, since this instance's memory
reduces the offset it stores.

With the three lines this instance proved false specifications: `address_moved_twice.c`'s
function with `ret == int(2)`, where C returns 1. In bi-abduction, 29 of `link.c`'s 31 bug
specifications at `--bi-unroll 2` had it read through `NULL` from an argument that is not null,
which it never does; none does now. Gillian-C asks its memory whether the two pointers are valid
before it compares them, and fails on an offset past the block; its bi-abduction answers 0
whatever the offsets are (2.27).

This instance's runtime reduces the offset (`EXTERN_wrap_offset`, `cse-memory/lib/External.ml`),
and `--assume-no-wrap` applies to it as to an offset at the memory's boundary.

Its 32-bit files, which a 64-bit build does not load, are not repaired. As far as reading tells, a
32-bit build would have the fault, since no arithmetic in those files wraps, of integers or of
pointers: a pointer moved by `2^31` twice would compare unequal to itself under `act`, and the
comparison would fail in the other modes. It would need a 32-bit memory as well, since this
instance's holds a pointer in 8 bytes and reduces an offset modulo `2^64`.

### 2.29 A `switch` on a value that is no number takes the default

**Reproduced:** `examples/concrete/switch_on_address.c`, `switch_on_address_no_default.c` and
`switch_on_undefined.c`, on Gillian-C.

The compiler tests the value of a `switch` for equality with each label (`Sswitch`,
`lib/gilgen.ml:577`). An address cast to an integer, or an undefined value, equals no label, so
the run goes on at the default, or after the `switch`. C leaves an undefined value there
undefined, and the number of an address is not known to the memory; CompCert's
`switch_argument` has no answer for either. `gillian-c exec` and `wpst` pass the three programs.

This instance asks first that the value is a number of the labels' kind (`i__switch_argument`,
`runtime/internals.gil`), and stops with `undefined_behaviour` where it is not.

### 2.30 `strcmp` compares signed characters

**Reproduced:** `examples/concrete/pass/strcmp.c`, on this instance with Gillian-C's line; on
Gillian-C, a comparison of two local arrays (**measured**).

`i__strcmp` gives the difference of two characters read at `int8signed`
(`runtime/internal_string.gil:14`), so `"\xff"` comes before `"a"`. C compares the characters as
`unsigned char`, whatever `char` is. This instance's `i__strcmp` casts the two to `unsigned char`
before it subtracts.

### 2.31 `calloc` gives a block where the product of its arguments does not fit

**Measured** on 2026-12-25, with `calloc(n, 4)` for an `n` of `2^62 + 1`. C gives `NULL`.

Gillian-C allocates the product, `2^64 + 4` bytes. `verify`, which takes `calloc`'s specification
on trust, proves that the pointer is not `NULL` and that two elements can be stored; `wpst` does
not end, as the body stores each byte; `exec` ends with the internal error `Z.Overflow`. This
instance's `calloc` gives `NULL` (`examples/concrete/pass/calloc_sizes.c`), and has no
specification.

### 2.32 `memset` of `2^63` bytes or more writes nothing

**Reproduced:** `examples/findings/memset_long.c` under `wpst` and `exec`, on both instances.

`i__memset` counts down from the length to 0, and a `size_t` of `2^63` or more is a negative number
there, so the loop has no round. C's `memset` writes past the block. Here zeros are one store, which
stops as out of bounds, and any other byte goes through Gillian-C's loop.

### 2.33 `>=` on a NaN is true in a concrete run

**Reproduced:** `examples/findings/nan_compare.c` under `exec`, on both instances: it returns 1,
where C returns 0. `wpst` returns 0.

`i__binop_cmpfs_ge` is written `not (a < b)` (`runtime/binops_common.gil:50`), and no order holds of
a NaN. The symbolic run's reducer turns the negation into `b <= a`
(`engine/FOLogic/Reduction.ml:1471`), which is what C computes, so the two modes differ there.
`<=` is written as itself, and is false in both.

## 3. Not explained

### 3.1 A read at a symbolic index after `calloc` is slow on Gillian-C

**Measured** on 2026-11-28 and, for `gillian-c3`, on 2026-12-25. The program below passes in
31 s on `gillian-c` and in 0.1 s on `gillian-c3`. With `malloc` and a loop that stores 0 at each
index in place of the `calloc`, it passes in 3 s on both. Gillian-C's `calloc` stores its 256
zeros byte after byte, where `gillian-c3`'s is one store; with Gillian-C's body `gillian-c3`
takes 32 s. What the 256 stores leave that makes the read slow has not been traced.

```c
#include <gillian-c/gillian-c.h>
#include <stdlib.h>
int main() {
  int n = 64;
  int *a = calloc(n, sizeof(int));
  int i = __builtin_annot_intval("symb_int", i);
  ASSUME(0 <= i && i < n - 1);
  int s = 0;
  for (int r = 0; r < 1; r++)
    s = s + a[i + r];
  ASSERT(s == 0);
  return 0;
}
```

### 3.2 `make string-bug` gives no answer on Gillian-C

**Measured** on 2026-11-28. `Gillian-C/examples/amazon`'s `string-bug` target, which its README
presents as a failing verification, printed no marker in 30 minutes on `gillian-c` and was
stopped. `bugs/string.c` allocates 8 bytes more than `logic/StringStruct.gil` states. In a
25-second sample of the run the procedure's body reaches its `return`; after it, the matching
of the postcondition rewrites nested `l-sub` and `l+` terms that grow as it goes. Whether the
run ends was not established.

On `gillian-c3` the same target fails in under a second, on all 4 paths, with "Couldn't satisfy
postcondition" (2026-12-23). Read through `logic/StringStruct.gil`, the string's array ends in
the 8 undefined bytes, so its last element, which `valid_aws_string_ptr` states is 0, is
undefined (`examples/amazon/PORT.md`, `bugs/`).
