# The fact that a list is defined

An element of an `ARRAY` may be undefined (`../verification/README.md`). A specification that
reads an array's values and needs them defined states `ints_in(xs, lo, hi)`: every element of
`xs` is an integer in `[lo, hi]`, both bounds included. It is CSE's pure fact
`Op1AllIn [ECInt lo (hi + 1)] xs` (`theories/Basics.v`). The programs here exercise how this
instance carries it, and `expected.txt` records each one's outcome beside what the Rocq gives.

    Gillian-C3/scripts/testDefined.sh

runs every program here and the two checks of `../verification/checks/` that state the fact,
and compares each run with `expected.txt`. The script says when a run fails.

## How the fact is carried

- **Beside its `ARRAY`.** A fact in the same star as an `ARRAY` of the same list, at the range
  of the array's chunk (`[0, 255]` at `char`), pairs with it. The pair is the array with the
  class `{{ "int" }}`, which the memory records on the run. A read, a split, a store, a copy
  and a merge of a recorded run know that it holds no undefined value.
- **Anywhere else**, the fact is the memory's predicate `<mem_defined>(xs, lo, hi; )`. The
  set of defined lists (`cse-memory/lib/stacks/Defined.ml`) keeps it beside the memory, above the
  map in the assembly both stacks share (`cse-memory/lib/stacks/CC_Stack.ml`). The set is this
  instance's own, in neither Gillian-C nor the Rocq. CSE keeps the fact in the path condition; as a
  quantified formula there, Gillian's solver does not carry it over a list of symbolic length.
  - **A produce enters the list in the set.** The entry first checks the fact against the path
    condition. It learns the fact's instances at the element terms `l-nth(xs, i)` that the
    path condition names, and each element of a list of literal length. The path vanishes if
    they contradict it.
  - **A new entry records runs.** The set records every run of the memory whose list it now
    decides. So a run is recorded whichever comes first, its array or its fact. The order in
    which the engine produces an assertion's parts is not the author's: a specification's in
    the reverse of the text, a callee's postcondition's arrays before its unpaired facts.
  - **A consume holds if the set decides the list**, and leaves the state as it was, since the
    fact is pure. Where the set does not decide the list, the consume fails in verification.
    In bi-abduction it enters the list, assuming the fact, as the engine assumes a pure fact
    there.
  - **What the set decides.** At a range, it decides:
    - a list it holds at that range or a narrower one;
    - a slice of a decided list;
    - a concatenation of decided lists;
    - a run (`l-repeat`) of a decided element;
    - a literal list of decided elements;
    - a list the path condition states equal to one of these, through up to four equalities.

    Where these fail, the set is widened by the path condition's equalities, up to four
    rounds, without the solver.
  - **The memory's node never asks the set.** A plain `ARRAY` produced over a decided list is
    produced with the class. An array with the class that the memory refuses, because its
    run is not recorded, is consumed plain, and holds if the set decides its list.
  - **The set is not a resource:** emptiness and the leak check read the memory alone.

**What a specification states.** It states `ints_in` of the list an `ARRAY` holds, or of a list
the rules above relate to it. The fact goes in a specification, a predicate or a lemma that
the path produces before the read. Where the fact stands in its star does not matter, nor
whether its array comes before or after it. A specification that gives the bytes back as a
plain `ARRAY` need not restate it. In `../amazon` that is two lines (`../amazon/PORT.md`).

## Limits

- **`ints_in` inside a formula is refused when the program is compiled.** This covers an
  `ints_in` under a negation, a conjunction, a disjunction, an implication or a quantifier,
  one in a logic command's branch condition, and one among a predicate's facts. The front end
  stops with:

      ints_in(...) stands as a conjunct of an assertion, where it is the memory's predicate
      <mem_defined>, and not inside a formula

  The fact stands only as a conjunct of an assertion.
- **A contradiction the path condition states after the fact enters is not checked against
  it.** That is an element the path condition names later, by a read of a run that is not
  recorded, or a contradiction through a term that is not `l-nth(xs, i)` of a decided list,
  such as a variable equal to an element.
  - In verification this costs completeness only.
  - In bi-abduction such a path could end in a bug specification for a bug that cannot happen,
    or in a success specification that no execution reaches. None has been seen.
- **The set decides less than a solver would.** It decides from one entry at a time, and
  nothing asks the solver about a list the rules and the widening leave undecided.
  `range_meet.c` states a list defined at `[0, 100]` and at `[50, 255]`. The set does not
  decide it at `[50, 100]`, though every element lies in both ranges.
- **A `types` assertion is checked against the typing environment alone.** In verification
  Gillian's matcher checks a `types` assertion with no solver call
  (`GillianCore/engine/Abstraction/matching_walker.ml`). In `readback_def.c` the callee's
  normalised precondition states an element an integer. At the call that element is
  `l-nth(l-sub(#c, 0, 2), 0)`, which has no entry in the typing environment, so `f` fails.
- **A stack without the undefined value is not built.** Where an element cannot be undefined,
  an `ARRAY` says at its chunk's range what the fact says. What `ints_in` would be on such a
  stack is open: the set kept, its predicate refused, or the fact compiled to the formula.

## The programs

`expected.txt` lists each procedure's paths, `s` or `f` in the order the engine reports them,
and whether the Rocq proves or refutes its specification. Each program's comment says what it
does and what the Rocq gives. **What the Rocq gives is read off the model's rules by hand: no
program here is checked in the Rocq.**

- **The order of produces** (`paired`, `after`, `before`, `post_paired`, `post_unpaired`,
  `nofact`). Each reads an element of a `char` array of symbolic count. The array is given by
  a precondition or by a callee's postcondition, with the fact paired, not paired and produced
  after or before the array, or absent. All five with a fact hold on both paths. `nofact`'s
  read may be undefined, so two of its four paths fail, as the Rocq refutes it.
- **A callee that gives the bytes back.**
  - `gb_plain`, `gb_paired` and `gb_nofact` give them back plain, paired, or with no fact.
  - `cat_part` and `cat_nofact` give them back in two parts, as
    `aws_byte_cursor_read_and_fill_buffer` does.
  - With the caller's fact, each caller's later read holds. With no fact anywhere, the read
    fails, as the Rocq refutes it.
- **The fact beside a predicate, by entailment, in predicates and lemmas** (`drop_def`,
  `entail_def`, `fold_def`, `outside_def`, `pred_auto_def`, `pred_unfold_def`, `lemma_def`):
  each holds. `fold_undef` folds a predicate that states the fact from an array not stated
  defined, and fails.
- **Split, store, copy, merge and loads** (`split_def`, `store_def`, `store_byte_sym_def`,
  `undef_tail_def`, `copy_def`, `merge_d_def`, `merge_z_def`, `merge_u_plain`, `narrow_def`,
  `sum_def`, `sum_def_lit`, `give_bytes_lit`): each holds.
- **The four the Rocq refutes:** `merge_u_def`, `give_undef_lit`, `give_undef_sym` and
  `noread_sym`. Each states defined, or a byte, what may be undefined, and each fails.
- **Through the path condition's equalities** (`less_def`, `eq_chain`, `eq_two`, `eq_part`,
  `slices_eq`): each holds.
- **The known failures:** `readback_def`'s `f` and `range_meet`'s `g`. The Rocq proves both,
  and each fails here for the reason given under "Limits".
- **Bi-abduction** (`biab_*`, at `--bi-unroll 1`, on the stack without the permission level).
  - Each program copies four bytes, so that `act`'s fix for the source is an array of four
    bytes of any content. It reads one byte, and returns it (`biab_ret_*`) or tests it
    (`biab_if_*`).
  - The `*_paired` and `*_unpaired` programs then assert the four bytes defined, paired and
    not paired; the `*_nofact` programs make no assertion.
  - **The counts.** Without the assertion the returning program gives 5 success and 4 bug
    specifications, and the testing one 0 and 7. With it they give 2 and 4, and 0 and 4.
  - **The read's undefined byte.** On three paths the byte read is undefined. The cast to
    `unsigned char` gives undefined, and the returning program ends with it: three of its
    success specifications. The testing program tests it, and gives three bugs there.
  - **What the assertion does.** It assumes the fact. The paths on which the path condition
    already holds a byte undefined, the one read among them, vanish at the entry's check.
  - **`biab_need_call`:** `need` gives 2 success and 4 bug specifications, and `call`, which
    calls it, 0 and 2. `need`'s success specifications state the fact in their postcondition.
