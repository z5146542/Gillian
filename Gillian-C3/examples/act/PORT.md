# Bi-abduction on Gillian-C3

`gillian-c3 act` infers specifications by bi-abduction: it runs each procedure from no
precondition, answers each miss of the memory with a fix that the inferred precondition takes
on, and retries the action. This directory holds:
- Gillian-C's six `examples/act` programs, copied unedited;
- in `table/`, the bi-abduction example CSE works through (`g.c`), one program for each miss of
  CSE's fix table that C reaches from no precondition, and `d2.c`, two fields of one structure
  read through the argument.

The fixes are CSE's (`[BiAbductionInstance.v] [miss_fixes]`). Gillian-C's (`get_fixes`,
`Gillian-C/lib/MonadicSMemory.ml`) are the reference for structure.

The engine is this branch's (commit `406d8cc3`). An action's error is written from the state of
the branch that raised it, and a fixed action is retried from the state of the branch that
missed, as CSE's `BIE_nomiss` and `BIE_miss` do. `../../FINDINGS.md` §1.17 to §1.21 say what
upstream's engine does instead, and the last table below sets the two side by side.

The bi-abduction runtime compares pointers as Gillian-C's does but in one place: `==` between
two pointers answers whether they are the same block and offset, where Gillian-C's answers false
(`runtime/binops_archi64_bi_exec.gil`, `i__binop_cmplu_eq`; `../../FINDINGS.md` §2.27). The
programs here compare pointers only with `NULL`, so no count below depends on it.

## Running it

    Gillian-C3/scripts/testACT.sh          # every program at --bi-unroll 1 and 2, but bst.c at 2
    Gillian-C3/scripts/testACT.sh --all    # and bst.c at 2 (about 4 s, 60 MB)

The script compares each procedure's numbers of tests, success specifications and bug
specifications with `expected.txt`. A run that exits non-zero, gives no result within its
limit, or reports other counts fails. The runs without `bst.c` at 2 take about 17 s.

`act`'s `--bi-unroll` bounds two things: how far a recursive call is run inline, and how many
times a path may fork. A path that forks past the bound is dropped with no specification
(`GillianCore/engine/general_semantics/general/g_interpreter.ml:2240`–`:2269`). At the
default of 1, every path stops at its first fork after the start.

## The fixes, as this instance writes them

| miss | fix (each alternative its own path) | Gillian-C |
| --- | --- | --- |
| the permission | `<mem_perm>(l; q)`, `q` fresh | none: each cell carries `Freeable` |
| `valid_pointer` without the bound | `<mem_bounds>(l; n)`, `n` fresh | none |
| a load's cells | `<mem_single>(l, o, ch; v)`, `v` fresh, an integer of the chunk's type in the chunk's range; at the pointer chunk first a pointer `{{ l', o' }}`, `o'` in `[0, 2^64)`, then an integer in the signed 64-bit range | an integer; at `Mptr` a pointer or null |
| a store's cells | the load's, or undefined bytes `<mem_hole>(l, o, o + size)` | undefined bytes, then the load's |
| `free` not covered | the permission and the bound where missing, and each gap as undefined bytes or a byte array of fresh contents at `"int8unsigned"` | none |
| the move's window | the permission, then undefined bytes or a byte array | none |
| a callee's precondition at a call | none | the cells, as for a load |

- **A fix of a miss at a location the path does not resolve also states that the two
  locations are one**, as CSE's `k(base e) = k(e)` does (`fix_facts`,
  `lib/cse_states/CseMemory.ml`).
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
  test the load branches on (`fix_values`, `lib/cse_states/BlockTree.ml`). It travels as the
  location fact does. So the load retried after the fix reads the integer as it is, on one
  path, as CSE's `g3_one_path` checks.
- **A block held under another name is not found.** The map looks a block up by its location's
  name (`PMap.ALocImpl`, `lib/cse_states/CseMemory.ml`), as Gillian-C's heap does. So where a
  callee's precondition names a location that is not a block the caller holds under that name,
  the consume misses, and an alias between the two locations is not explored.
  - Against Gillian's branching lookup (`PMap.BaseImplSat`, a branch per stored location), run
    on the same programs at `--bi-unroll` 1 to 3, it gives the same success specifications.
  - It does not give `bst.c`'s `e_remove` 5 bug specifications at 2 and 17 at 3, each one
    where `t->right` lies in `t`'s own block and `d_find_min` reads it at a misaligned offset.
  - It does not give `dll.c`'s `d_listAppend` its one bug specification at 2 and 3, which takes
    `x`'s block to be the block `a_makeNode` has just allocated, something no run reaches.
  - `bst.c` at 2 takes 4 s here, 21 s with the branching lookup.
- **An abort vanishes in `act`.** CSE derives nothing from it (`vanish_aborts`,
  `lib/cse_states/CseMemory.ml`). An error still gives its bug specification.

## The table programs

Fixes in the order a run takes them, each the fix `[BiAbductionChecks.v]` states for the same
miss. Counts are success and bug specifications at `--bi-unroll` 1 and 2.

| program | fixes | Gillian-C3 | Gillian-C |
| --- | --- | --- | --- |
| `l.c`, a load | the permission and the location (`m1_load`); an integer (`m4_load_size`) | 1S 3B, 1S 3B | 1S 1B, 1S 1B |
| `s.c`, a store | the permission and the location (`m1_any_level`); an integer or undefined bytes (`m6_store_size`) | 1S 3B, 2S 3B | 1S 1B, 2S 1B |
| `ll.c`, a `long` load | the permission and the location; a pointer or an integer (`m4_load_ptr_chunk`) | 1S 3B, 2S 3B | 1S 1B, 1S 1B |
| `h.c`, `free` | the permission, the bound and the location (`m8_free_absent`); the block as undefined bytes or a byte array | 1S 0B, 3S 2B | 1S 0B, 1S 1B |
| `g.c` | `m1_load`, `m4_load_size`, `m9_g_bounds`, `m9_g_tail` | 0S 3B, 4S 5B | 0S 1B, 0S 2B |
| `f.c` | `m1_load`; a short at `o(p + 2)`; the bound and the gap below the short (`m9_f_bounds_gap`); the tail (`m9_f_tail`) | 0S 3B, 5S 5B | 0S 1B, 0S 2B |
| `m.c`, `memcpy` | the source's permission and location (`m10_move_absent`) and cells (`m12_move_cells`); the destination's (`m13_move_dst_absent`, `m13_move_dst_cells`) | 3S 8B, 4S 8B | 0S 0B, 0S 0B |
| `d2.c` | two loads (§"Where the differences come from", F2) | 3S 3B, 7S 3B | 1S 1B, 2S 1B |

- **A load's bug specifications are one per check that fails**: the level below what the
  access needs, the offset not a multiple of the chunk's alignment, and `p` null (the
  runtime's assert). `l`'s at the default:
  - `! ((o mod 4) == 0)` with `1 <= q`;
  - `q < 1`;
  - `p == NULL`.
- **What C cannot reach under `act`.**
  - The misses of `valid_pointer` (`m1_valid`, `m3_valid`) and the runs behind `if (p != 0)`
    (`m2_load`, `m5_load_cell`, `m7_store_cell`, `m9_perm_gap`, `m9_perm_only`) cannot be
    reached: the bi-abduction runtime compares a pointer with `NULL` without asking the memory
    (`runtime/binops_archi64_bi_exec.gil`, `i__binop_cmplu_eq`, as Gillian-C's).
  - `drop_perm` has no C construct.
  - `fresh_key_*` arise from no run from no precondition.
  - Each of these is checked on the memory instead, in `test/biabduction/test_fixes.ml`.
- **`g` at `--bi-unroll 4` gives five success specifications.** Gillian-C gives none at bounds 1
  to 4: its `free` has no fix.
  - **CSE's `g_inferred_spec`** is the one where the tail is undefined bytes. Its precondition
    holds `<mem_perm>`, `<mem_single>` at the offset of `p` with the value in the `int` range,
    `<mem_bounds>` and `<mem_hole>` from `p + 4` to the bound, and its postcondition
    `<mem_freed>` with `1 <= q`, `3 <= q`, `4 < n`, the offset 0, and the location fact.
  - **The others:**
    - the bound exactly 4 (CSE's other specification);
    - the tail a byte array (CSE's other fix);
    - two whose precondition contradicts their postcondition (F3).
  - **The offsets in its preconditions are written `(2^64 + (o mod 2^64)) mod 2^64`.** The
    anti-frame, which holds none of the path's facts, takes each fix's offset modulo 2^64 when
    it is produced. In the three whose pre- and postcondition agree, the precondition's own
    facts make it `o`.

## Gillian-C's examples/act

Per procedure. S and B are the success and bug specifications. Both tools run on this
branch's engine.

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

Times are each tool's own per-procedure seconds; Gillian reports peak memory per run, not per
procedure. Run on 2026-12-01.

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
| `sll.c` | 15S 2B, 0.12 s, 32 MB | 10S 18B, 0.67 s, 37 MB |
| `dll.c` | 6S 5B, 0.13 s, 33 MB | 6S 15B, 0.43 s, 35 MB |
| `priQ.c` | 5S 2B, 0.13 s, 32 MB | 5S 10B, 0.32 s, 35 MB |
| `kvmap.c` | 2S 0B, 0.1 s, 32 MB | 2S 4B, 0.17 s, 35 MB |
| `sort.c` | 2S 0B, 0.1 s, 32 MB | 2S 4B, 0.2 s, 35 MB |
| `bst.c` | 5S 6B, 0.16 s, 32 MB | 4S 20B, 0.48 s, 37 MB |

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
| `priQ.c` | `e_dequeue` | 2 | 0 | 2 | 5 | 5 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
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
| `sll.c` | 22S 3B, 0.2 s, 33 MB | 19S 39B, 1.55 s, 42 MB |
| `dll.c` | 12S 5B, 0.16 s, 33 MB | 13S 30B, 1.12 s, 40 MB |
| `priQ.c` | 8S 3B, 0.22 s, 33 MB | 21S 21B, 4.55 s, 64 MB |
| `kvmap.c` | 6S 0B, 0.11 s, 32 MB | 13S 19B, 2.24 s, 46 MB |
| `sort.c` | 7S 0B, 0.13 s, 32 MB | 6S 7B, 0.53 s, 37 MB |
| `bst.c` | 10S 6B, 0.19 s, 33 MB | 11S 35B, 4.12 s, 56 MB |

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
  - Specifications whose precondition contradicts their postcondition: 0 at 1, 32 at 2.
- **F4. A retried action forks only where its miss did.**
  - Gillian's engine retries a fixed action from the state of the branch that missed
    (`biabduction/BiState.ml:466`–`:489`). So a miss on each side of F2's order is fixed and
    retried on that side alone.
  - Exact duplicates: 0 at 1 and at 2.
- **F5. Fix alternatives CSE's table has and Gillian-C's lacks**: undefined bytes or a byte
  array, an integer of unknown value at the pointer chunk, and `free`'s fixes.
  - CSE's table.
  - `e_dequeue` in `priQ.c` gives 5 success specifications at 2, Gillian-C none: its `free`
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
    takes 2.4 of `bst.c`'s 4.1 s.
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
    dropped among them.

    | program | procedure | dropped at | specifications | given at |
    | --- | --- | --- | --- | --- |
    | `table/d2.c` | `k` | 1 | 1 | 2 |
    | `table/d2.c` | `k` | 2 | 1 | 3 |
    | `sll.c` | `listCopy` | 2 | 1 | 3 |
    | `bst.c` | `d_find_min` | 2 | 1 | 3 |
    | `kvmap.c` | `b_get`, `b_put` | 2 | 1 each | 3 |
    | `priQ.c` | `b_insert` | 2 | 1 | 3 |

## Flags that cut cases in bi-abduction

Three flags of `gillian-c3`, off by default. Without them everything above holds as written,
and `testACT.sh` checks `expected.txt`; `testACT.sh --cuts` runs with all three and checks
`expected-cuts.txt`.

| flag | what it assumes | where the test is |
| --- | --- | --- |
| `--assume-aligned` | an access's offset is a multiple of its chunk's size | the load's and the store's alignment test (`access_window`, `lib/cse_states/BlockTree.ml`), the only alignment test with a failing side |
| `--assume-level` | a block's level reaches what the action needs | the load (1), the store (2), the move's source (1) and destination (2) (`with_level`, `lib/cse_states/PermLayer.ml`), `drop_perm` (3), `free` (3, `lib/cse_states/FreeOverride.ml`) |
| `--assume-no-wrap` | an offset or a size crossing the pointer boundary lies in `[0, 2^64)` | `wrap` (`lib/cse_states/CseMemory.ml`): every access's offset, a stored pointer's offset, the move's offsets and size, an allocation's size, and a window resource's start in a consume or a produce |

- **What a cut does** (`lib/cse_states/Cuts.ml`). At a test it takes the passing side wherever
  that side is satisfiable, and adds it to the path. It takes the failing side only where the
  passing side is unsatisfiable and the failing side satisfiable, so only where failure is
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

**What they buy**, the six programs, each run alone, the median of three, success/bug, time,
peak memory, and the solver's queries at 2. Run on 2026-12-01.

| configuration | 1 | 2 | 3 | queries at 2 |
| --- | --- | --- | --- | --- |
| no flag | 29S 71B, 2.25 s, 37 MB | 83S 151B, 13.73 s, 65 MB | 199S 426B, 54.35 s, 155 MB | 3390 |
| `--assume-aligned` | 29S 43B, 2.06 s, 37 MB | 83S 89B, 13.14 s, 64 MB | 199S 274B, 51.50 s, 147 MB | 3161 |
| `--assume-level` | 29S 43B, 2.15 s, 37 MB | 83S 88B, 13.59 s, 64 MB | 199S 219B, 53.05 s, 146 MB | 3333 |
| `--assume-no-wrap` | 29S 71B, 2.20 s, 37 MB | 62S 127B, 4.23 s, 40 MB | 92S 191B, 6.91 s, 46 MB | 1158 |
| all three | 29S 15B, 1.84 s, 36 MB | 62S 26B, 3.52 s, 39 MB | 92S 42B, 5.81 s, 43 MB | 904 |
| Gillian-C | 35S 15B, 0.75 s | 65S 17B, 1.01 s | 86S 22B, 1.66 s | |

**What they cost**, specification by specification, against the run without flags: the
fourteen programs at 1 and 2, the six at 3 and `g` at 4. A flagged specification counts as an
unflagged one when the two are equal up to a renaming once each wrap
`((2^64 + (x mod 2^64)) mod 2^64)` is replaced by `x` and the assumed facts are set aside, or,
failing that, when the flagged facts are equivalent (z3) to the unflagged ones with the
assumed facts added.

- **`--assume-aligned`:** every one of the 354 success specifications stays; the 255
  misaligned bug specifications go, and nothing else.
- **`--assume-level`:** every success specification stays; the 323 bug specifications of a
  level too low go, and nothing else.
- **`--assume-no-wrap`:** 354 success specifications become 215. 187 stay, their offsets
  written unwrapped; 167 go:
  - 114 whose precondition contradicts their postcondition (F3);
  - 25 that state an offset wrapping round (F2), such as `d2.c`'s fields below `p`;
  - 20 that come back in another form: `f.c`'s 4, `priQ.c`'s `e_dequeue` 12 and `sll.c`'s
    `listDispose` 4, the offset written as the length of the byte list below it;
  - 8 that come back one bound higher (6) or two (2): `priQ.c`'s `b_insert` 4 and
    `kvmap.c`'s 4. Without the flag a store or a load on their path has several results,
    one per layout the wrap allows, and theirs is not the first; with it the layouts are
    gone, theirs is the first, and only an action's first result raises the fork count
    (`../../FINDINGS.md` §1.21).

  Of the flagged success specifications, 8 have no unflagged one: the fields of `d2.c`'s `k`,
  `sll.c`'s `listCopy`, `dll.c`'s `e_listCopy`, `sort.c`'s `d_sort` and `bst.c`'s
  `d_find_min` in their order with no wrap, 8 in all, where the unflagged runs have them
  wrapped round. The bug specifications: misaligned 152 to 59, level too low 190 to 49, null
  pointer 26 to 14, and the 13 others go.
- **All three:** the successes of `--assume-no-wrap`; every misaligned and level bug
  specification goes, and null pointer 26 to 14.
- **`g` at 4:** CSE's `g_inferred_spec` is inferred with every flag, the same four resources
  (`<mem_perm>`, `<mem_single>` at the offset of `p`, `<mem_bounds>`, `<mem_hole>` from `p + 4`
  to the bound). With `--assume-no-wrap` its offsets are `o` and `o + 4` where the run without
  flags writes them wrapped. With `--assume-no-wrap` the two specifications whose
  precondition contradicts their postcondition go; the bound exactly 4 and the byte-array tail
  stay.

## This engine beside upstream's

Gillian-C3's counts, success and bug, with the time and peak memory of each run, on upstream's
engine (`9f4297c6`) and on this branch's (`406d8cc3`), at `--bi-unroll` 1 and 2. Run on
2026-12-01.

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
