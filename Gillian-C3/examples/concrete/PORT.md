# Concrete execution on Gillian-C3

`gillian-c3 exec` runs a C program on a concrete memory, and `gillian-c3 bulk-exec` runs a
folder of them, each expected to return 0, as Gillian-C's do. The memory is CSE's whole
memory over the shaped tree (`bot_theories/ShapedMemory.v`, `Shaped_Memory_F`), written by
hand from its step functions (`ShapedStack.v`, "The step as a function"), one OCaml function
for each Rocq function, each naming the function it follows. It is not the canonical block the
proofs use; its steps are the canonical block's on the canonical forms, and it simulates
CompCert's memory through the stack (`ShapedMemory.v`'s header).

This directory holds, in `pass/`, programs that check themselves; in `differs/`, programs on
which this instance does not give C's answer; and at its top, programs that must fail.

## Running it

    Gillian-C3/scripts/testConcrete.sh

1. Gillian-C's six `examples/concrete` programs through `bulk-exec`, from Gillian-C's sources,
   as Gillian-C's `scripts/testConcrete.sh` runs them (the one concrete run CI makes): each
   returns 0.
2. The programs of `pass/`, through `bulk-exec`, through `exec` and through `wpst`: each
   returns 0 in all three. A program checks itself: `main` returns 0, or the number of the
   first check that fails. The script reads the return value off `exec --debug`'s final state
   and off the last state of `main` in `wpst`'s log at `-l normal`.
3. The programs of `examples/integers` with no symbolic input, which check themselves with
   `ASSERT`, through `exec` and `wpst`: each returns 0 in both.
4. The programs of `differs/`, through `exec` and `wpst`: each gives the result recorded in the
   script, in both modes.
5. The programs of this directory, each through `exec --debug`: each exits as recorded, and
   its error names the recorded reason.

The checks of the memory against the Rocq are in `cse-memory/test/concrete`, in `dune build
@cse-memory/test/runtest`: `test_concrete.ml`, every closed computation of
`ShapedTreeChecks.v`, `ShapedMemoryChecks.v` and the concrete section of `PtrArrayChecks.v`,
and runs whose results Rocq computes (`Eval vm_compute` of the memory's `step`); and
`differential.ml`, 60 random action sequences (787 steps) whose results Rocq computed, each
compared whole, outcomes, outputs and trees (`cse-memory/test/concrete/differential/gen.py` makes
the sequences and the expected results, and says how).

## The memory

| file | what it is | follows |
| --- | --- | --- |
| `cse-memory/lib/cse_concrete/Val.ml` | CSE's values, the part the step reads, and the port's two floats | `theories/Basics.v` |
| `cse-memory/lib/cse_concrete/NodeConfig.ml` | the chunks, their names, alignment, the pointer chunk, byte order | `CC_NodeInstantiation.v` |
| `cse-memory/lib/cse_concrete/IntSingle.ml`, `FragmentSingle.ml` | an integer, or a piece of a pointer, and their bytes | `IntSingle.v`, `FragmentSingle.v`, `PtrSingle.v` |
| `cse-memory/lib/cse_concrete/UndefinedSingle.ml` | the full single: a pointer single's value, or undefined; the runs of zeros and of undefined bytes | `UndefinedSingle.v`, `UniformFamily.v` |
| `cse-memory/lib/cse_concrete/ArrayNode.ml`, `CompactNode.ml` | what a leaf holds: values at a chunk, any of which may be undefined, or a run of zeros or of undefined bytes; split, merge, load, store | the concrete halves of `ArrayNode.v` and `CompactNode.v` |
| `cse-memory/lib/cse_concrete/TreeNode.ml` | owned or not owned; the fold test | `TreeNode.v`, `CompactNode.v` (`Compact_Fold`) |
| `cse-memory/lib/cse_concrete/ShapedTree.ml` | the block: Gillian-C's tree over CSE's nodes | `ShapedTree.v` |
| `cse-memory/lib/cse_concrete/ShapedMemory.ml` | the permission level, `free_mm` and its override, the map and its pointer boundary, the move, `valid_pointer` above them, the step | `ShapedStack.v`, `ValidAdder.v` |
| `Gillian-C3/lib/CMemory.ml` | Gillian's concrete memory: the runtime's actions crossed to the step, the global environment beside it | |
| `Gillian-C3/lib/cRunner.ml` | `bulk-exec` | Gillian-C's |

**Values.** Gillian-C's runtime passes and expects Gillian-C's values. An `int` or a `long` is
CSE's one integer; a pointer `{{ loc, ofs }}` is CSE's pointer, its offset wrapped modulo
`2^64` at the boundary (`norm_val`); `undefined` stores undefined bytes; a null pointer is the
integer 0, as Gillian-C writes it. A load reads an integer back as a `long` at `int64` and as
an `int` at any other chunk, a pointer as `{{ loc, ofs }}`, and undefined bytes as
`undefined`. A location and an offset the runtime passes apart are one pointer, which the
memory's boundary takes apart again; `free` is handed the block's base. A block is named by
its location: a global's is the one the compiler names it by, and the `n`th allocation's is
`$l<n>`, the name Gillian-C's concrete memory gives its block `n` (`step` allocates at the least
key past every held one).

**Errors.** An action that does not succeed ends the run as an error of the program, with the
memory's outcome and outputs: an error, or a miss, which in a whole memory is an error too.
For instance `mem_free: error ["map-lookup err: sub"; $l1; "free err: double free"]`: the map
names the block, the free layer the reason.

**Where it is not the Rocq, it is the port's symbolic memory**, for a reason recorded in
`bot_theories/GILLIAN_PORT.md` §11.2:
- **Floats** (§8): a `single` at `float32` and a `float` at `float64` are stored as a value of
  the full single at their own chunk (`UndefinedSingle.Float`). They are read back at their own
  chunk, read as `0.0` over a window whose bytes are all the integer zero, however they were
  stored, and as `undefined` anywhere else (`CompactNode.float_load`). A byte of a float is a
  byte of that float (`Float_byte`), as a pointer's is its fragment: a store over part of it
  leaves the others, all of them in order are the float again, and at an integer chunk each
  reads `undefined`. Bytes are one float's where the bits agree, so `-0.0` is not `0.0`, and a
  NaN is itself. CSE has no float chunk.
- **The chunk `ptr`** is `int64`, as the symbolic memory's `ByteArith.norm_chunk` reads it.
- **Globals** are allocated at their location, holding zeros at level 3 (`allocglobal`), then
  stored and given their permission by `dropperm`, as the symbolic memory does them. CSE's map
  allocates only at a fresh key.
- **`dropperm`** sets the block's one permission from the permission's name (§11.2 item 8).
- **`--allocated-functions`** gives each function a block of one undefined byte at level 0.
- **`alloc`** takes the low bound 0 only, as every call the runtime makes does.

## What differs from Gillian-C's concrete memory

Gillian-C's concrete memory is CompCert's `Mem` behind Gillian-C's runtime
(`Gillian-C/lib/CMemory.ml`), with a size header before each `malloc`ed block.

- **Globals and string literals run.** Gillian-C's runtime zeroes a global with `setZeros`,
  which its concrete memory refuses, so it runs no program with one (`FINDINGS.md` §2.16).
- **A read before a block is an error.** Gillian-C's `malloc` keeps the size in the 8 bytes
  before the pointer, so `*(p - 1)` reads it (`wrapped_offset.c`, `FINDINGS.md` §2.20).
- **A float is a float at its own chunk only.** CompCert stores a float's bits, so it can be
  read back as an integer, or copied by a loop over `char`; here that reads `undefined` (§8), and
  so does a `float` read over integer bytes that are not all zero, or over bytes of two floats,
  which CompCert decodes (below). Over zero bytes both read 0, and a float copied in pieces by
  `memcpy` is the float on both.
- **A `float` reads back as stored.** Gillian-C's concrete memory crosses a `float` into
  CompCert's as a `double`'s bits and reads `2.5f` back as about `1.9e-09` (`FINDINGS.md`
  §2.21).
- **A pointer to a function can be stored.** Gillian-C's concrete memory looks for a block
  number in the location's name, which a function's location does not have (§2.16).
- **An integer is untyped**: an `int` stored at `int64` holds the integer, where CompCert writes
  undefined bytes. Compiled C does not do it.
- **The move answers nothing**, as CSE's does; Gillian-C's concrete move answers the
  destination, and its runtime's `memcpy` returns that answer. Here the runtime's `memcpy` and
  `memmove` return their first argument, in both modes (`FINDINGS.md` §2.18).
- **The errors say why**: Gillian-C's concrete error is `unit`.
- **Cost.** A write rebuilds each parent on its path. A parent's node is the merge of its
  children, as in the Rocq, but it is computed when it is first read: CSE's merge of two
  defined nodes, or of defined bytes and undefined ones, materialises their bytes, so a write
  costs its path and a read the window it reads. The shaped tree, as Gillian-C's, is not
  rebalanced: a block written byte by byte from the start becomes a chain as deep as the block
  is long, and each access walks it and computes its height for the descent's fuel
  (`frame_fuel`, as in the Rocq). Undefined and zero runs stay compact, and `calloc` and a
  `memset` of zeros are one leaf, by the action `mem_store_zeros`, where Gillian-C's runtime
  stores byte after byte. A read of each byte in turn is still quadratic in the block's length.

The runtime is Gillian-C's but in seven places, each a fault of Gillian-C's: a global
initialised with an address is set up (`FINDINGS.md` §2.17), `strlen` counts with an integer
and `rand` gives one (§2.22), a moved pointer's offset is reduced modulo `2^64` (§2.28), a
`switch` stops on a value that is no number (§2.29), `strcmp` compares unsigned characters
(§2.30), and `calloc` gives `NULL` where the product of its arguments does not fit (§2.31).
Besides, zeros are one store, as said above. `ASSERT` and `ASSUME` link in a concrete run, where
Gillian-C's compiler resolves them only in symbolic testing and verification (§2.19).

Three things fail the same way on both, and are Gillian's: `exec --debug` cannot print a failed
assertion, such as a false `ASSERT` (`FINDINGS.md` §1.22: exit 1 without `--debug`, 125 with);
comparing `undefined` stops the run with an internal error (§1.23); and a false `ASSUME`, which
leaves the run with no result, stops it with an internal error of Gillian's console, exit 125
(§1.24; Gillian-C does not link the program).

## Programs that must fail

Each was run with `exec --debug`, on 2026-12-02, the last four on 2026-12-25.

| program | CSE's rule | Gillian-C | Gillian-C3 |
| --- | --- | --- | --- |
| `out_of_bounds_by_one.c` | the bound: "outofbounds" (`lookup_step`) | exit 1 | exit 1, "outofbounds" |
| `use_after_free.c` | a freed block: "free sub: use after free" (`free_step`) | exit 1 | exit 1, the same |
| `double_free.c` | "free err: double free" (`free_step`) | exit 1 | exit 1, the same |
| `free_interior.c` | a lone pointer must be a block's base: "addr-map err: address" (`addr_tr`) | exit 1, the runtime's `fail[free]` first | exit 1, the runtime's `fail[free]` first |
| `free_dropped_permission.c` (a `const` global) | level 1: "free err: perm" (`pfree_step`) | exit 125: cannot set up the global | exit 1, "free err: perm" |
| `store_to_string_literal.c` | level 1: "perm: too low" (`perm_step`) | exit 125: cannot set up the literal | exit 1, "perm: too low" |
| `misaligned_access.c` | "misaligned" (`mutate_step`) | exit 1 | exit 1, "misaligned" |
| `undefined_load.c` | the load reads `undefined`, and succeeds (`node_load`) | exit 125: the comparison after it raises (`FINDINGS.md` §1.23) | exit 125, the same |
| `wrapped_offset.c` (`*(p - 1)`) | the offset is `2^64 - 1`: "outofbounds" (`ptrofs_nat`, `lookup_step`) | exit 0: reads its own header | exit 1, "outofbounds" |
| `wrapped_address_store.c` (a store past the end, under a test that an address moved by `2^63` twice is the address) | the bound: "outofbounds" (`lookup_step`) | exit 125: `Z.Overflow` | exit 1, "outofbounds" |
| `switch_on_address.c`, `switch_on_address_no_default.c` | none: CompCert's `switch_argument` has no value for an address | exit 0: takes the default (`FINDINGS.md` §2.29) | exit 1, "a switch on a value that is no number" |
| `switch_on_undefined.c` | none: nor for an undefined value | exit 0, the same | exit 1, the same |

## Programs that check themselves

Each returns 0 in C (checked with gcc 16.2 at `-O0 -fwrapv`), and under `bulk-exec`, `exec` and
`wpst` on this instance. `FINDINGS.md` §2.25 has what `gillian-c exec` does with them.

| program | what it checks |
| --- | --- |
| `pass/int_arith.c` | `+`, `-`, `*` at `int`, `unsigned`, `long`, `unsigned long`, `char` and `short`, with a wrap at each |
| `pass/int_div.c` | `/` and `%`, signed and unsigned, at `int` and `long`, with negative operands |
| `pass/int_shift.c` | `<<` and `>>` at each width and signedness: arithmetic and logical right shifts, a left shift's wrap |
| `pass/int_bitwise.c` | `&`, `\|`, `^`, `~`, with negative operands and masks |
| `pass/int_unary_casts.c` | unary `-` and `~`, the casts between widths and signedness, signed and unsigned comparisons |
| `pass/floats.c` | a `float` and a `double` in a struct, copied by assignment and by `memcpy`, loaded; the operations the front end translates (below); the conversions |
| `pass/pointers.c` | pointers in a struct, the struct copied whole and by two `memcpy` calls that cut a pointer; `==`, `<`, `<=` in one block, against `NULL`; offsets, subtraction; a pointer cast to an integer and back; a pointer to a pointer |
| `pass/memory_functions.c` | `memcpy`, `memmove` overlapping in both directions, the pointer each returns, `memset`, `calloc`, a `char` array and a string literal read |
| `pass/globals.c` | a scalar left to zero, one initialised, an array, a `const`, a `static long`, a `char` array, a struct; read, written, written through a pointer |
| `pass/function_pointers.c` | a function called through a pointer held in a variable, passed as an argument, stored in an array (no `--allocated-functions` needed: nothing compares a function's address) |
| `pass/global_addresses.c` | globals initialised with addresses: of a global, of an array's element, of a string literal, of a function, of a `static` in a `static`; a struct with pointer fields, an array of pointers, a pointer to a pointer; each read, followed, compared, written through |
| `pass/strlen.c` | `strlen` of a string literal, of a `char` array and of a suffix of it, of the empty string |
| `pass/strcmp.c` | `strcmp`, with a character above 127, which comes after the others |
| `pass/address_wraps.c` | an address moved by `2^63` twice, up and down, as an `unsigned long` and as a pointer: it is where it was |
| `pass/calloc_sizes.c` | `calloc` of 16384 bytes, of none, and of a product that does not fit in a `size_t`: `NULL`; `memset` of zeros inside a block, and of no byte |
| `pass/float_from_calloc.c` | a `float` and a `double` read from `calloc`'d memory |
| `pass/float_cut.c` | a `float` and a `double` copied in pieces by `memcpy`: in halves, across an array's elements, inside a structure, and with one byte away while its place holds another; a NaN in halves |
| `pass/float_zeroed.c` | a `float` and a `double` read over zero bytes: set by `memset`, copied in by `memcpy` from an `int` 0, a `long` 0 and `calloc`'d bytes, stored a byte at a time |

**Floats, as the front end compiles them** (this instance and Gillian-C alike, `FINDINGS.md`
§2.6): a `float` has `+`, `-`, `*`, `<=`, `>=`; a `double` has `+` and `/`; the conversions
between `float`, `double` and the integer types are all translated here. Every other operator
on either ends the run with an internal error at compile time, so `pass/floats.c` compares two
floats for equality with `<=` and `>=`.

## Programs that differ from C

| program | C | `exec` | `wpst` | why |
| --- | --- | --- | --- | --- |
| `differs/float_single.c` | 0 | returns 1 | returns 1 | `float` arithmetic is done in double precision (`FINDINGS.md` §2.23); Gillian-C does the same |
| `differs/float_from_int_bytes.c` | 0 | fails | fails | a `float` over integer bytes that are not all zero reads `undefined` (below) |
| `differs/float_two_floats.c` | 0 | fails | fails | a `double` over the low half of one and the high half of another reads `undefined` (below) |

**A `float` read over integer bytes.** A `float` load reads the float stored at its chunk; `0.0`
over a window whose bytes are all the integer zero, however they were stored (by `calloc` or
`memset`, as an `int` or a `long` 0, or copied in by `memcpy`); and `undefined` over anything
else: a float at the other chunk, bytes of two floats, a pointer or a piece of one, an undefined
byte, an integer byte that is not zero. Both memories read it so (`float_load` in
`cse-memory/lib/cse_concrete/CompactNode.ml`, `load_read` in
`cse-memory/lib/cse_states/Node.ml`); the symbolic one, over bytes whose values the
path does not decide, has two outcomes, `0.0` where they are all zero and `undefined` where they are
not. It is the load only: a store over zero bytes is of the value stored, and a specification's
`float` points-to is not found over zero bytes.

C defines the `float` that `float_from_int_bytes.c` reads, the one the bytes of the `int` 1
encode, and the `double` that `float_two_floats.c` reads, so these programs differ from C rather
than failing as the programs at this directory's top do, each of which does something C leaves
undefined. Gillian-C's concrete memory decodes the bytes, as C does, and returns 0 for the first
(`FINDINGS.md` §2.24).

## Measured beside Gillian-C

On 2026-12-23, each run alone, the median of three; wall-clock time of the whole command
(compilation included) and peak resident memory.

| program | `gillian-c exec` | `gillian-c3 exec` |
| --- | --- | --- |
| `sll.c` | 54.5 ms, 32.0 MB | 55.2 ms, 33.0 MB |
| `bst.c` | 53.3 ms, 32.3 MB | 54.2 ms, 32.7 MB |
| `dll.c` | 56.7 ms, 32.1 MB | 58.1 ms, 32.7 MB |
| `sort.c` | 52.3 ms, 32.2 MB | 54.0 ms, 32.8 MB |
| `priQ.c` | 52.5 ms, 31.9 MB | 54.2 ms, 33.0 MB |
| `kvmap.c` | 51.0 ms, 32.0 MB | 53.8 ms, 32.9 MB |
| all six, `bulk-exec` | 160.0 ms, 34.0 MB | 161.9 ms, 34.4 MB |

`calloc(n, 1)`, measured the same way on 2026-12-25 at a load of 1.6: with a read of the first and
the last byte, and with a read of each byte, which is the cost the reference carries:

| `n` | reads | `gillian-c exec` | `gillian-c3 exec` |
| --- | --- | --- | --- |
| 1024 | two | 58 ms, 33.2 MB | 54 ms, 34.3 MB |
| 4096 | two | 77 ms, 34.8 MB | 55 ms, 34.7 MB |
| 16384 | two | 150 ms, 43.3 MB | 55 ms, 34.6 MB |
| 1024 | each byte | 110 ms, 33.2 MB | 131 ms, 38.1 MB |
| 4096 | each byte | 275 ms, 36.0 MB | 667 ms, 43.6 MB |
| 16384 | each byte | 0.95 s, 45.9 MB | 10.5 s, 52.9 MB |
