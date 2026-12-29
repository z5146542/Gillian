# Verification examples

The seven programs Gillian-C's `scripts/testVerif.sh` verifies and the pair its
`scripts/testMultifile.sh` verifies, copied from `Gillian-C/examples/verification/` and
`Gillian-C/examples/multifile/verification/`, with the edits below. `checks/` holds eighty-three
small programs for forms the copies do not use.

    Gillian-C3/scripts/testVerif.sh

runs all of them. It fails if a run fails, or if a run obtains no symbolic test, which is how a
specification with a false precondition passes vacuously. Thirty-four programs state a false
specification, and the script fails if one is proved. Seven more state a specification that
this instance refuses by name, and the script checks the message.

## How the logic differs from Gillian-C's

- **A block's permission is stated once, by its own assertion.** A points-to, a struct, `ARRAY`,
  `ZEROS`, `UNDEFS` or `PART` states no permission:
  - `MALLOCED(p, n)`, and with it `-m>` and `MARRAY`, states the block's bound `n` and the
    permission `malloc` gives it, `Freeable`;
  - `x -g> v` states the global's permission, at the level CompCert gives the global;
  - any other block needs `PERM(p, level)`.

  The level is an integer from 0 to 3, or one of `Nonempty`, `Readable`, `Writable`,
  `Freeable`. A load needs `Readable` and a store `Writable`.
- **A permission stated twice makes the assertion false**, since a permission is exclusive. A
  precondition that states one twice therefore passes vacuously, with "Obtained 0 symbolic
  tests", which the script reports as a failure.
- **An integer states its range.** `int(e)` and `long(e)` state the range of their word, and a
  struct's integer member the range of its type. An element of an `ARRAY` of `char`, `int16`
  or `int` is undefined or an integer in the range of its chunk: `[0, 2^8)`, `[0, 2^16)`,
  `[-2^31, 2^31)`. An element of an `ARRAY` of `long` may also be a pointer, which is stored
  at the same chunk.
- **An `ARRAY` of `char` may state a pointer's bytes instead.** Byte `i` of the pointer
  `[ #l, #o ]` is its fragment `[ #l, #o * 8 + i ]`. An array whose list is written out, every
  element such a pair, is an array of fragments: `ARRAY(p, char, 4, [ [ #l, #o * 8 ], .. ])` is
  the first half of a stored pointer. The eight fragments in order are the pointer, and one of
  them read as a `char` is undefined, as in CompCert.
  - The front end marks the array for the memory, with the class `{{ "ptr" }}` beside the
    `{{ "int" }}` of `ints_in`. At a call the memory answers before it sees the list, so the
    mark is what tells it that fragments are asked for.
  - Anywhere else an `ARRAY` of `char`, `int16` or `int` holds integers, and a pointer or a
    fragment in one is refused by name. That covers a list that mixes fragments and integers, a
    list given through a variable (`#q == [ .. ]` beside `ARRAY(p, char, 8, #q)`), and a
    callee's `ARRAY(p, char, 8, #q)` where the caller holds a pointer's bytes.
  - A list that a predicate still folded hides, beside an array outside it, is not seen when
    the array is stated. The array is then one of integers. Where a byte of it is read after
    the predicate is unfolded, the run stops with a type error. Where it is read before, the
    path is dropped: the run says `Vanished`, and proves whatever is claimed. Write such a
    list in the array itself.
- **`PART(p, type, i, j, v)` states some bytes of a value**: bytes `i` to `j`, the last left
  out, of `v` stored at `type`, the first of them where `p` points. The types are those of
  `ARRAY`. `PART(p, ptr, 3, 8, ptr(#l, #o))` is what is left of a stored pointer when its first
  three bytes are written over, for `p` three bytes past the pointer's place.
  - `v` is a value that a cell of the type holds: a pointer or `NULL`, a float, or an integer
    in the type's range. `i` and `j` are numbers. Bytes that the value does not have, a value
    written at another type, and a number that the type does not hold are refused by name.
  - Parts of one value, side by side, are the value. Two parts under two names are not, unless
    the specification says that the names are equal.
  - It does not state that the value's place is aligned, as a points-to does: a program may keep
    some bytes of a value where the value could not lie. A function that puts a pointer together
    from its parts has to know that its place is aligned from elsewhere, as from
    `p == ptr(#a, 0)`.
  - A part of a pointer is what the pointer's fragments in an `ARRAY` of `char` say, in one
    line. A function that asks for the fragments can be given a `PART`, and gives back the
    fragments. A list of fragments can be claimed or given as a `PART` only where it is the
    whole pointer.
- **A pointer is valid where the specification owns its byte.** C's test of a pointer against
  `NULL`, and its comparisons of pointers, ask whether a pointer is valid. The memory answers
  from the block's bound where the specification owns it (`MALLOCED`, `-m>`). Elsewhere it
  answers true where the specification owns the byte the pointer points at, or, for a pointer
  one past the end, the byte before it. Where it owns neither, there is no answer, and the
  verification fails.
- **A points-to states its alignment** and that its object lies in the address space. So
  does `ARRAY`, and `MARRAY` with it: its offset is a multiple of the element's size, and its
  elements end below `2^64`. `ZEROS`, `UNDEFS` and `PART` state that their bytes end there,
  and `MALLOCED(p, n)` that `n` is below `2^64`. A block is smaller than `2^64` and these lie
  inside it, so the pointer one past their end is a pointer too.
- **A pointer's offset lies in `[0, 2^64)`**, as CompCert's `Ptrofs.unsigned`. A pointer a
  specification gives, `ptr(l, o)` and a struct's pointer member each state it. C's pointer
  arithmetic and the memory take an offset modulo `2^64`, and these facts make that the
  identity for every pointer a specification names.
- **An `ARRAY`'s elements may be undefined**, as CompCert's memory may hold undefined bytes.
  A specification that reads an array's values and needs them defined states
  `ints_in(list, lo, hi)`: every element of the list is an integer in `[lo, hi]`.
  `../defined/README.md` says how it is carried and what it cannot be.
- **`ZEROS` is claimed of any bytes that are zero, and `UNDEFS` of any that are undefined**,
  however they came to be: stored one by one, or given back as an `ARRAY`. Where the path does
  not say that they are, the claim fails. Two things that are true are not proved:
  - `ZEROS` over a float. The engine takes `-0.0`, which has a byte that is not zero, for `0.0`
    (`../../FINDINGS.md` §1.28).
  - `ZEROS` over an `ARRAY` of which only `ints_in(list, 0, 0)` says that it is zero.
- **`ARRAY`, `ZEROS` and `UNDEFS` of size 0 own nothing.**
- **A float is a number to the engine**, so a specification takes `0.0` and `-0.0`, which are
  equal, for one value (`../../FINDINGS.md` §1.28).
- **Integers wrap**, as in CompCert, so a specification whose arithmetic can overflow states
  the bound under which it holds.
- **A loop without an invariant is followed to its last round.** Gillian-C ends a path after 100
  branches and reports the specification as proved. Here `verify` sets no such limit, so it does
  not end on a loop whose rounds the precondition does not bound: such a loop needs an invariant.

## Byte order

Multi-byte integers are stored little-endian, as on CompCert's x86-64 target. The option
`--big-endian` stores them most significant byte first, as Gillian-C's memory does. A program
written for that order passes it, for example one that reads big-endian fields through
byte-order conversions defined as the identity.

## Outcomes without the edits

`gillian-c3 verify` on Gillian-C's unedited files:

| program | outcome |
| --- | --- |
| `sll.c` | 9 of 10 specifications; `listLength` fails |
| `dll.c`, `priQ.c`, `sort.c`, `batch.c` | all verify |
| `vector.c` | 2 of 4; `vector_new_capacity` and `vector_realloc_buffer` fail |
| `array.c` | `push` fails: no permission for `ar` (`Perm_missing`) |
| `sll_a.c` + `sll_b.c` | 8 of 9; `listLength` fails |

`dll.c`, `priQ.c`, `sort.c`, `batch.c`, `sll_a.c` and `sll.h` are copied unchanged.

## The edits

`diff -ru Gillian-C/examples/verification Gillian-C3/examples/verification` shows them.

1. **`sll.c` and `sll_b.c`, `listLength`:** the precondition adds
   `((len #alpha) <=# 2147483647)`. `return 1 + listLength(x->next)` wraps at `INT_MAX`, so
   for a longer list the result is not the length the postcondition states.
2. **`vector.c`, `vector_new_capacity`:** the precondition adds
   `(#capacity <# 2305843009213693952)` (`2^61`). `malloc(sizeof(int) * capacity)` wraps at 64
   bits for `capacity >= 2^62`, and the buffer is then smaller than the predicate says.
3. **`vector.c`, `vector_realloc_buffer`:** the precondition adds `(0 <=# #nc)` and
   `(#nc <# 2305843009213693952)`.
   - The bound is needed since `calloc` gives `NULL` for a product of `2^64` or more, and the
     function does not test for it.
   - `0 <=# #nc` is needed because `vector` is `nounfold`, so its fact `0 <= cap` is not
     available at the call to `calloc`.
4. **`array.c`, the predicate `valid_array`:** it adds `PERM(ar, #lvl) * (2 <=# #lvl)`. `ar`
   is reached only by `->`, so nothing else states its permission, and `push` stores to it.
5. **`array.c`, `valid_array` and `push`:** `valid_array` gains an out parameter `capacity`,
   bounded by `2^61`, and `push`'s precondition requires `capacity < 2^60`.
   - `push`'s guard `SIZE_MAX / 2 - 1 < ar->capacity` lets a capacity up to `2^63 - 2` through.
     The doubled capacity times `sizeof(int)` then wraps, `malloc` and `memcpy` get wrapped
     sizes, and the store after them is out of bounds: an overflow in the program.
   - With Gillian-C's `SIZE_MAX` of `4294967295` the guard stopped below `2^31`, which hid it.
   - The edit states the precondition under which `push` is correct, and leaves the code as it
     is.

## Checks

| program | what it shows |
| --- | --- |
| `checks/char_field_range.c` | a `char` member read back through a struct predicate is the value the predicate holds |
| `checks/global_points_to.c` | `-g>` gives a global's cell and permission: `Writable` for `g`, which `set_g` writes, and `Readable` for the `const` `k` |
| `checks/float_points_to.c` | `float(..)` is a C `double`, and `PERM` states a block's permission |
| `checks/one_past_end.c` | the pointer one past an `ARRAY`'s end, computed by C's `+`, stored and read back, is the pointer `p+` names |
| `checks/empty_window_ptr.c` | a pointer that owns nothing (an empty `ARRAY`'s), stored and read back, is the same pointer |
| `checks/big_endian.c` | run with `--big-endian`: a 16-bit integer written one byte at a time reads back with its first byte most significant; without the option it fails |
| `checks/null_test.c` | a pointer tested against `NULL`, where the specification owns the `int` it points at but not its block's bound: the test is true |
| `checks/null_test_malloced.c` | the same test, where the specification owns the whole block |
| `checks/byte_is_a_byte.c` | the element of a `char` array the specification states defined is in `[0, 255]` |
| `checks/first_byte.c` | a byte copied out of a `char` array of symbolic length that the specification states defined is in `[0, 255]` |
| `checks/store_300_is_44.c` | `300` stored as an `unsigned char` reads back as `44` |
| `checks/array_window.c` | an element of an `ARRAY` of `int` at a symbolic offset and a symbolic index is written and read back: the array's alignment and fit keep the access from being misaligned or wrapping |
| `checks/global_address.c` | a global initialised with another's address: `main`, whose body sets the globals up from their initialisers, reads through it with no resource in its precondition |
| `checks/branch_outs.c` | a predicate folded over an `int16` the specification does not state defined: reading its two bytes as `char`s gives two branches, two undefined bytes and the integer's two bytes, and each branch folds the predicate with its own |
| `checks/address_moved_twice.c` | a pointer moved by `2^63` twice is where it was: C's pointer arithmetic is modulo `2^64` (`../../FINDINGS.md` §2.28) |
| `checks/address_moved_twice_false.c` | the same function, stated to find the two pointers different: refused at its postcondition |
| `checks/loop_rounds.c` | a loop without an invariant, of up to 110 rounds, followed to its last round |
| `checks/loop_rounds_false.c` | the same function, with a claim that only the rounds after the 105th refute: refused at its postcondition |
| `checks/zeros_any_size.c` | `calloc`, and a `memset` of zeros, of a size that is not known, by their bodies: neither has a specification |
| `checks/zeros_one_more_false.c` | `calloc`, stated to give a block one byte longer: refused at its postcondition |
| `checks/zeros_last_byte_false.c` | a `memset` that leaves out the last byte, stated to reach it: refused at its postcondition |
| `checks/zeros_null_false.c` | `calloc` of a size that does not fit in a `size_t`, stated to give a block: refused at its postcondition |
| `checks/invariant.c` | a loop whose invariant does not list the variable that the loop changes in its `[[bind]]` |
| `checks/invariant_forgets_false.c` | the same loop, with an invariant that does not say what the variable is: refused at its postcondition |
| `checks/invariant_pointer_false.c` | an invariant with a pointer that is another in each round, and a claim that has nothing to do with it: refused at its postcondition |
| `checks/invariant_broken_false.c` | an invariant that a round breaks: refused at the invariant |
| `checks/copy_undefined.c` | an `unsigned char` and a `short` that nothing has set, copied: a cast to a narrow type gives an undefined value for one |
| `checks/copy_one_less_false.c` | a `memcpy` of one byte less than the block, stated to copy it all: refused at its postcondition |
| `checks/loop_copy.c` | a loop that copies a block of a size that is not known, and may hold undefined bytes: the match of its postcondition unfolds more than one predicate of the invariant |
| `checks/loop_copy_false.c` | the same loop, storing another value: refused at the invariant |
| `checks/fragments_load.c` | a pointer's eight bytes, stated one by one and loaded together, are the pointer |
| `checks/fragments_and_pointer.c` | the same eight bytes stated as fragments and as a pointer: each states what the other does |
| `checks/fragments_half.c` | a callee is given each half of a stored pointer's bytes in turn and gives it back: the pointer is whole again |
| `checks/fragments_overwritten.c` | a store over one byte of a pointer leaves the other seven as they were |
| `checks/fragments_call_false.c` | a caller that passes one byte of a pointer on, stated to return another value: refused at its postcondition |
| `checks/fragments_half_false.c` | `fragments_half.c` with the first half, stated to find another value through the pointer: refused at its postcondition |
| `checks/fragments_swapped_false.c` | the eight bytes with two the other way round, stated to be the pointer: refused at its postcondition |
| `checks/fragments_overwritten_false.c` | the store over one byte, stated to leave the pointer: refused at its postcondition |
| `checks/fragments_wrong_byte_false.c` | a callee that asks for byte 6 of a pointer where byte 7 is: refused at the call |
| `checks/fragments_mixed.c` | an array of a fragment and an integer: refused by name |
| `checks/fragments_variable.c` | a pointer's bytes in a list that a variable names: refused by name |
| `checks/fragments_predicate.c` | the same in a predicate, unfolded in the body: refused by name there |
| `checks/fragments_unknown_list.c` | a callee that asks for eight bytes, and is given a pointer's: refused by name at the call |
| `checks/fragments_unknown_list_false.c` | the same, where the caller's claim is false and would be proved if the callee were given the bytes: refused by name at the call |
| `checks/facts_word.c` | the word `facts` in a C comment and as the name of a variable |
| `checks/nested_loops.c` | two nested loops whose invariants bind the same variable, each for its own value |
| `checks/rebound_false.c` | a loop that gives another value to a variable that its invariant leaves unbound: refused by name |
| `checks/rebound_frame_false.c` | the same for a variable that the invariant does not mention, and the state outside the loop does: refused by name |
| `checks/cut_array.c` | four ints copied in two pieces, the first of which ends inside an int: the copy is the list |
| `checks/cut_array_false.c` | the same, with the second piece one byte early: refused at its postcondition |
| `checks/cut_element.c` | a byte of an array of a length that is not known, moved away before a loop and back after it: the array holds the list that it held, whether or not its elements are stated defined |
| `checks/cut_element_false.c` | the same, with the byte moved back to another place: refused at its postcondition |
| `checks/cut_pointer.c` | the same for a stored pointer, and a byte of it whose place is not known |
| `checks/cut_pointer_false.c` | the same, with the byte moved back to the place after its own: refused at its postcondition |
| `checks/cut_float.c` | a double copied in two pieces with a loop between them is the double |
| `checks/cut_float_false.c` | a double copied in two halves, stated to leave undefined memory: refused at its postcondition |
| `checks/cut_float_zero_false.c` | half of 0.0 beside half of -0.0, which are equal and differ in a byte, stated to be 0.0: it reads undefined, and the run stops there |
| `checks/bytes_back.c` | a byte of an array's element, loaded and stored back: the array holds the list that it held; and an int copied one byte at a time, in no order |
| `checks/bytes_back_false.c` | two bytes of an int, each stored in the place of the other, stated to leave the int: refused at its postcondition |
| `checks/lent_as_bytes.c` | an int, a long and four ints, each lent as bytes to a function that gives the same bytes back: each is what it was |
| `checks/lent_as_bytes_false.c` | an int lent to a function that may give other bytes back: refused at its postcondition |
| `checks/zeros_back.c` | `ZEROS` claimed of a zero loaded and stored back, of a byte that a test shows to be zero, of null pointers, and of zeros lent as an `ARRAY` |
| `checks/zeros_back_false.c` | the byte after the zero that was loaded, stored in its place: refused at its postcondition |
| `checks/zeros_tested_false.c` | a byte that may be zero, and may be another: refused at its postcondition |
| `checks/undefs_lent.c` | undefined bytes lent as an `ARRAY` and given back |
| `checks/undefs_lent_false.c` | the same, with a store to one of the bytes before: refused at its postcondition |
| `checks/undefs_float_false.c` | the first half of a double of an array, copied, stated to be undefined: refused at its postcondition |
| `checks/part_join.c` | two parts of one pointer, side by side, are the pointer |
| `checks/part_join_false.c` | parts of two pointers, stated to be the first: refused at its postcondition |
| `checks/part_away.c` | a part of a pointer kept elsewhere, also where no pointer could lie, and put back |
| `checks/part_away_false.c` | the same, with one byte less put back: refused at its postcondition |
| `checks/part_lent.c` | a function that is given a part of a pointer, which may be `NULL`, and copies it |
| `checks/part_lent_false.c` | a function that is given a part of a pointer, whose caller states another value for what the pointer points at: refused at its postcondition |
| `checks/part_other_bytes_false.c` | a function that is given other bytes of a pointer than it asks for: refused by name at the call |
| `checks/part_integer.c` | parts of an `int`, an `unsigned short` and a `long` |
| `checks/part_integer_false.c` | half of an array's element, stated to be of another element: refused at its postcondition |
| `checks/part_float.c` | parts of a double and of a float |
| `checks/part_float_false.c` | parts of two doubles, stated to be the first: refused at its postcondition |
| `checks/part_invariant.c` | an invariant that names a part of a pointer |
| `checks/part_invariant_false.c` | the same, with a part of another pointer: refused at the invariant |
| `checks/part_bounds.c` | bytes that an `int` does not have: refused by name |
| `checks/part_other_type.c` | a part of a pointer whose value is written as an `int`: refused by name |
| `checks/part_out_of_range.c` | a part of a `short` that is 70000: refused by name |
