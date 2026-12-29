# Gillian-CHERI

An instance of Gillian for C on a CHERI machine, where every pointer is a capability: it
has a tag, bounds and permissions beside its address, and each access is checked against
them. It runs a program with known values (`exec`), or with symbolic inputs (`wpst`), and
it checks the specifications in the comments of the C file (`verify`). `act` is not
offered.
With `-a` it takes a GIL file in place of a C one; what it says of capabilities is
claimed for compiled C alone, since a GIL file can write out any capability. Such a file
writes a branch on a Boolean that may be unknown as an equation, `goto [ b = true ]`:
under a lone variable the engine can stop with "term is not Boolean".

## The compiler

The instance reads one C file and calls the compiler `c2gil`, which translates it to GIL.
The compiler is a program of its own and is not installed with this repository. Its
source is the branch `goto2gil` of https://github.com/z5146542/esbmc, and that branch says
how to build it. The instance looks for `c2gil` on the `PATH`; the environment variable
`C2GIL` names another one:

    C2GIL=/path/to/c2gil dune exec -- gillian-cheri wpst program.c

The options `-I`, `-D` and `-W` are passed on to it:

    dune exec -- gillian-cheri exec -I include -D TWIN program.c

| what happens | what the instance reports | exit code |
| --- | --- | --- |
| there is no compiler | `The compiler from C to GIL, c2gil, cannot be run`, and the two ways to name one | 124 |
| the compiler refuses the program, or it is no C program | `c2gil does not translate program.c`, with the compiler's message | 2 |
| the compiler itself fails | `c2gil failed on program.c`, with its status and its message | 124 |
| an annotation is refused | `Refused annotation in program.c`, with the reason | 2 |

A warning of the compiler goes to standard error, and the run goes on. So does its message
for a function that it does not translate, under `verify`: the other functions are checked. A
`spec` of that one is refused. An `axiomatic spec` is not, and the run says that it is taken
on trust.

## Specifications

They are written as for Gillian-C, and the package `cse-annotations` reads them:

    /*@ spec get(x) {
      requires: (x == #x) * (x -> struct ln { #d; #n }) * PERM(x, #k) * (1 <=# #k)
      ensures: (ret == #d) * (#x -> struct ln { #d; #n }) * PERM(#x, #k)
    } */
    int get(struct ln *x) { return x->data; }

The compiler does not read them. It hands over the layout of the structures and the types and
names of the functions and the globals, and `lib/gil_logic_gen.ml` writes the GIL.

| annotation | what it says here |
| --- | --- |
| `p -> T` | `p` has enough rights for a `T`: the tag, bounds that contain a `T` at its address, and the rights to load and to store. For a `T` with a pointer in it, also the rights to load and to store capabilities, those that are not global too |
| `p -m> T` | `p` is what `malloc` gives for a `T`: the whole block, which can be freed |
| `x -g> T` | the global variable `x` |
| `ARRAY(p, T, n, xs)` | the rights of `p -> T`, for `n` elements, whose content is the list of numbers `xs`. `ints_in(xs, low, high)` beside it says that no element is undefined |
| `UNDEFS(p, n)`, `ZEROS(p, n)` | the same rights for `n` bytes that are undefined, or that are zero as `calloc` and `memset` give them |
| `PART(p, T, i, j, v)` | bytes `i` to `j`, the last left out, of the value `v` held as a `T`, the first of them where `p` points; and the rights to load and to store those bytes alone |
| `MALLOCED(p, n)` | `p` is what `malloc` gives for `n` bytes |
| `PERM(p, k)` | the permission level of the whole block of `p`, which no capability carries: at least 1 to load, 2 to store, 3 to free |
| `p p+ n` | `p`, with its address moved by `n` bytes and all else as it is |
| `NULL`, `ptr(0, 0)` | the null pointer |
| `int(n)`, `long(n)` | the integer `n`, as C sees it: 4000000000 in an `unsigned`. The two are one value; after an arrow they also name a cell of 4 and of 8 bytes |

Some of it needs care:

- `p -> T` asks for the right to store, of a function that only reads too.
- A pointer that C finds equal to `NULL` has the address 0, and its bounds or rights may be
  others than those of `NULL`. So `not (p == NULL)` in an annotation does not say that the
  test `p != NULL` holds. `p -> T` does.
- An `ensures` does not name a parameter, whose value may have changed. A logical variable
  names the one before the call: `x == #x`.
- `verify` follows a loop without an invariant round by round, to the last one. It does not
  end if neither the `requires` nor the program sets a limit on the rounds.
- `verify` runs the bodies of `calloc` and `memset`, as every body: the instance has no
  specification of its own that it takes on trust. Zeros are one store, whether the length
  is known or not. `memset` writes any other byte in a loop, one after the other. With an
  unknown length that loop has no last round, and the function that calls it cannot be
  proved.
- `calloc(n, size)` gives `NULL` if `n * size` is not below 2^64, as C's does, and otherwise a
  block. So a function that does not test what it gets needs a limit on `n` in its
  `requires`.
- `ZEROS(p, n)` is claimed of any `n` bytes that are zero, however they came to be: by one
  store of zeros, by a 0 or a `NULL` in each element, or as an `ARRAY` given back by a
  function. So is `UNDEFS(p, n)` of bytes that are undefined. Where the path does not say that
  they are, the claim fails. With either one can call a function that asks for an `ARRAY`.
- In `PART(p, T, i, j, v)`, `i` and `j` are numbers, and `T` is one of the types that `ARRAY`
  names, or `ptr`: `PART(p, ptr, 8, 16, #v)` is the upper half of a pointer. Bytes that a `T`
  does not have, a value written at another type, and a number that a `T` does not hold are
  refused by name. Two parts of one
  value, side by side, are the value. For an integer they give `p -> T` too. For a pointer that
  asks for more, which no part says: that it lies at a multiple of 16, and the rights to load
  and to store capabilities.
- `calloc` makes the padding of a structure zero, and `p -> T` and `p -m> T` say that it is
  undefined. So a structure with padding that comes from `calloc` is neither, nor can a
  function that asks for one take it. What can be claimed is `MALLOCED(p, n) * ZEROS(p, n)`,
  with `n` the size of `T`: its fields then read as 0 and `NULL`.
- An `ensures` that contradicts itself stops the run with "Postcondition of f seems
  invalid". Often one variable stands for two things, as in
  `(#p -> struct s { #x }) * (ret == int(#x))`: there `#x` is the whole value of the field,
  `int(..)` included, and then the number in it.
- The range in `ints_in` is known of an element that a function reads only if the list is
  written out, as `[#a, #b]`. Otherwise a claim on that number can fail, and in an array of
  unknown length `ret == int(#r)` does, since it states the range of the type.
- What stands after the definitions of a `pred`, as `facts:`, is known wherever the
  predicate holds, and what folds it has to prove it.
  A function that holds two lists needs one: where both are `NULL`, `verify` may take one
  for the other, and does not know that their contents are equal. With
  `facts: ((not (p == NULL)) || (alpha == nil))` it does (`reverse` in
  `examples/annotated/linked_list.c`).
- `p -> #x` asks for a value in the cell. One that has none yet, as a local without an
  initial value, is `UNDEFS(p, 4)`.
- As in Gillian-C, `verify` does not tell a leak. Nor does it always tell that a `requires`
  can never hold, one with `p -> int(#n)` twice for example: the function is then not
  checked, and all that shows it is that no line "Verifying" names it.

Refused, each with its reason:

- `float`, `single`, `funptr`, and `ptr` with other fields than 0;
- a structure that is passed or returned by value; unions, bit-fields, and structures whose
  layout the compiler does not give;
- arrays of pointers, of structures, and of unsigned integers of 4 or 8 bytes;
- a string literal: that of a function with a `spec`, or of one without any that it calls;
- an annotation in the body of a function without a `spec`;
- a `spec` of a function that is only declared. It needs an `axiomatic spec`.

### In the body of a function

A function with a `spec` may have annotations in its body, which `verify` follows. `exec`
and `wpst` leave them out, and say so.

    /*@ spec count(n) {
      requires: (n == int(#n)) * (0 <=# #n)
      ensures: (ret == int(#n))
    } */
    int count(int n)
    {
      int i = 0;
      __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n)");
      while (i < n)
        i++;
      return i;
    }

The proof steps are `fold p(..)`, `unfold p(..)`, `unfold_all p`, `apply` with a lemma,
`assert`, `branch (..)`, and `if (..) { .. } else { .. }` around others. In
`assert [[bind #a]] ..` the name `#a` is given to what the state has there, and in
`unfold p(x) [[bind #a: #b]]` to the predicate's own `#b`. A lemma has its steps after
`proof:`.

A name of the program is the value that the variable has at that place. An array is its
address, as in C. A structure, and any variable whose address the program takes, has no
value there, and naming it is refused.

An invariant stands before its loop, with only straight code between. `verify` checks it
there, runs one round from any state that it allows, and checks it again. A variable that
the loop changes has any value that the invariant allows, in each round and after the loop.
So the invariant has to say what is needed of it:

    int i = 0;
    __builtin_annot("invariant: (0 == 0)"); /* nothing is known of i in the loop */
    while (i < 3)
      i++;
    return i;

`[[bind ..]]` lists the logical variables that may have another value in each round. One that
it leaves out has one value for the whole loop, and is refused if it has none before the loop.
The program's variables need not be listed.

The instance asks more of an invariant than Gillian-C:

- **A logical variable gets a value once on each way through the function.** A step or an
  invariant that binds a name which has one is refused, and so is a step of a lemma's proof
  that binds a name of the hypothesis. The engine would give the new value to a variable of
  the program too, if it knows that one by the name.

That refuses some correct programs, too. What to write instead:

| refused | why | instead |
| --- | --- | --- |
| two loops in a row, or one in another, whose invariants both bind `#i` | `it binds #i, which the invariant at program.c:4 names: bind another name` | `#j` in the second |
| a step with `[[bind ..]]` in a loop without an invariant | `it gives values to names, and is in a loop without an invariant, which would do that in each round: give that loop one too` | an invariant for that loop |
| an annotation in a function without a `spec` | `the function g has no specification, and a function with an annotation in its body needs one` | a `spec` for that function |

The branches of an `if`, in C or in an annotation, may bind the same name.

Some true claims need help, or are not proved:

- With two lists in the `requires`, a test of one pointer against `NULL` may need a step
  after it, such as `unfold list(x)`, before the `ensures` is proved.
- A step or an `ensures` that needs the content of two folded predicates may fail. It is
  proved with an `unfold` of each before it.
- A loop up to an `end` pointer needs an array of at least one element. For none the
  addresses are not known to be in order.
- A loop with an invariant that has another one inside it cannot be left by `break` or
  `return` once the inner one has ended. The engine stops with "Malformed loop identifiers".

### What a success rests on

An author can have something taken on trust. Every run of `verify` then ends with a line
for each such thing, below its answer:

    All specs succeeded: 0.110904
    The specification of next is taken on trust. The body of the function is not looked at.

- An `axiomatic spec`: of a function that is only declared, of one that the compiler does
  not translate, or of one that has a body.
- A lemma without `proof:`.
- What an `import` of a GIL file brings in: its specifications, unless it is a
  `verify import`, its lemmas that have no proof, and the facts of its predicates. What it
  marks as internal is never checked. The programs of `examples/` are C and import no GIL,
  so the suites do not test these lines.

These are no specifications, and no line tells of them:

- "Vanished" after the name of a function says that no path reached its end. The engine
  counts that as proved, and it proves nothing. A function whose `requires` never holds has
  no line at all.
- A `spec` speaks of the calls that return: of a function that always calls itself, every
  `ensures` is proved.
- `malloc` always gives a block, so what a program does with `NULL` from it is not looked
  at. A path ends at an `__ESBMC_assume` that does not hold.
- `--proc`, `--lemma` and `--procs-only` name what is checked, and the rest is not.
  `--incremental` keeps earlier answers for what has not changed.
- A GIL file that is run with `-a` can take anything on trust, and the instance does not
  read it for that.

## Where objects lie

The start of an object is not known, so its address has no number. What is the same
wherever the objects lie is answered. Another question stops the run with an error by its
name:

| error | the question |
| --- | --- |
| `address_as_number` | what number an address is, as in a comparison with 4096, a product, or a cast to `int` |
| `address_order` | the order of two addresses in different objects, or in one object where one is outside or they are signed |
| `address_equality` | whether two addresses in different objects are equal, or two pointers into different objects of which one is not inside; whether an address outside its object is 0 |
| `comparison` | the order of two pointers into different objects |

An address here is an integer that comes from a pointer. Three things are taken for
granted, which C does not promise:

- Every object starts at a multiple of 16. So the address of a `char` array has its four
  low bits 0, and a capability stored at the start of one is aligned.
- Two objects do not overlap, so pointers into two of them are unequal where both are
  inside. A pointer at the end of its object is not inside, since the other may start
  there. The bounds of the pointer decide, so one at the end of narrower bounds is not
  inside either, nor one without its tag. An object of no bytes has no inside. C says that
  two of them are unequal, and here the comparison stops, since the start of one may be the
  end of another object. A pointer to an object that is gone, such as a copy of a freed
  pointer, still counts as inside. So it is unequal to one into a new object, which may in
  fact lie at the same place.
- Pointers into one object are ordered by their offsets, which wrap at 64 bits. The
  machine's order is another only if one was moved around the end of the address space:
  `x + (1ul << 63) > x` is false here.

## Where things are

- `lib/`: the memory, on the shared package `cse-memory`, and the front end,
  `ParserAndCompiler.ml`, with `gil_logic_gen.ml` for the annotations and `Facts.ml` for
  what the compiler says of the program.
- `runtime/`: the procedures in GIL that a compiled program calls, for C's operators, for
  `malloc`, `memcpy` and the like, and for the functions of `cheriintrin.h`. The
  predicates that specifications use are in `logic_cap.gil`.
- `examples/`: programs with their expected endings. `scripts/testPrograms.sh` runs them,
  and needs the compiler.
- `test/`: unit checks in OCaml, run by `dune runtest`. They need no compiler.
