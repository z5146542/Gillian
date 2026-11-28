# What building Gillian-C3 found in Gillian

Behaviours of Gillian's core and of Gillian-C met while building this instance, kept so that
each can be reported or fixed later. None has been reported upstream.

File and line numbers are at commit `9f4297c6`, the commit this branch starts from. Each
entry says how it was established:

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
With bounded integers the whole suite runs in 18 s.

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
1 and 3).

- `sll.c`'s `listLength` returns `1 + listLength(x->next)` as an `int`, and is specified to
  return the length of any list. The sum wraps at `INT_MAX`.
- `vector.c`'s `vector_new_capacity` allocates `sizeof(int) * capacity` bytes for any
  capacity. The product wraps at 64 bits, and the buffer is then smaller than specified.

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
(`examples/verification/README.md`, edit 6).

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

## 3. Not explained

### 3.1 A read at a symbolic index after `calloc` is slow on both instances

**Measured** on 2026-11-28. The program below passes in 31 s on `gillian-c` and in 32 s on
`gillian-c3`. With `malloc` and a loop that stores 0 at each index in place of the `calloc`,
it passes in 3 s on both. Since both instances pay the same, the cost is in what the shared
GIL `calloc` leaves in the memory or the path, and in neither memory model. It has not been
traced.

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
