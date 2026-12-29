# The amazon suite on Gillian-C3

`Gillian-C/examples/amazon/`, the verification of the header deserialisation of the AWS
Encryption SDK for C, copied with the edits below. `README.md` is Gillian-C's description of the
suite. `../verification/README.md` says how the annotation logic of Gillian-C3 differs from
Gillian-C's.

## Running it

The `Makefile` runs `dune exec -- gillian-c3 verify` (`gillian-c3 verify` under
`GITHUB_ACTIONS`) with Gillian-C's flags and `--big-endian` on every target:

    make                          # every file, every specification
    make proc PROC=<procedure>    # one procedure's specifications
    make bugs                     # the three targets of bugs/, each expected to fail

`--big-endian` stores multi-byte integers most significant byte first, as Gillian-C's memory
does. The suite reads big-endian fields through `aws_ntoh16` and `aws_ntoh32`, which `base.h`
defines as the identity.

## Outcomes

Each specified procedure, run alone with `make proc`. A procedure counts as verified when three
things hold:
- it ends in `Success`;
- every difference between its paths and Gillian-C's is explained below;
- each case of its postcondition, broken on purpose by changing one value it states (a return
  value, a permission level), fails.

The third matters because a path that ends without a result prints no marker. The lemmas a
procedure applies are checked separately ("Lemmas", below). No verified procedure applies a lemma
that does not verify.

### Verified

Paths per test (`;` between tests), Gillian-C3 / Gillian-C:

| procedure | paths | why they differ |
| --- | --- | --- |
| `is_known_type` | 3 / 3 | |
| `aws_cryptosdk_algorithm_is_known` | 1; 11 / 1; 11 | |
| `aws_cryptosdk_algorithm_ivlen` | 1; 1 / 1; 1 | |
| `aws_cryptosdk_algorithm_taglen` | 1; 1 / 1; 1 | |
| `aws_byte_buf_init` | 2 / 2 | |
| `aws_string_destroy` | 1; 1 / 1; 1 | |
| `aws_byte_cursor_advance` | 10 / 10 | |
| `aws_byte_cursor_read_and_fill_buffer` | 6; 5 / 6 | one test per case of `optPerm` for the cursor's buffer. The first has Gillian-C's count; in the second the buffer is `NULL`, so the cursor is empty |
| `aws_string_new_from_array` | 3; 1 / 2 | a test for `bytes == NULL`, where only the empty string can be made. In the first test, the store of the allocator at offset 0 of the new block, `17 + len` undefined bytes, branches on whether 8 divides the `9 + len` undefined bytes after it (undefined bytes beside a run at a wider chunk, `../act/PORT.md` F9); both sides end in the same state |
| `aws_byte_buf_clean_up` | 1; 2 / 1; 2 | |
| `aws_byte_cursor_read` | 4; 1; 3; 1 / 4 | one test per pair of `optPerm` cases, the first with Gillian-C's count. A `NULL` destination forces length 0, and a `NULL` buffer allows no successful read |
| `aws_byte_cursor_read_u8`, `_be16`, `_be32` | 3; 2 / 3 | the first test has Gillian-C's paths; the second, for a `NULL` cursor buffer, has only the two failing reads |
| `aws_cryptosdk_hdr_clear` | 18 / 18 | |
| `parse_edk` | 22 / 22 | |
| `aws_cryptosdk_enc_ctx_deserialize` | 18; 2; 2 / 18; 2; 2 | |
| `aws_cryptosdk_hdr_parse` | 212; 2 / 214 | the second test, a `NULL` buffer (`optPerm`), has 2 paths that Gillian-C runs within its one test |

`aws_cryptosdk_hdr_parse`'s first test ends in 208 `s` and 4 `v`, against Gillian-C's 210 `s`
and 4 `v`. Each `v` is an infeasible path. The postcondition does not match the path; the
matcher's recovery then unfolds a predicate the state holds, and no definition of that
predicate is consistent with the state, so no state is left to check. Gillian-C's 4 read the
count of encrypted data keys with fewer than two bytes left, which the precondition's
malformed-keys predicate (`BRawEncryptedDataKeys`) does not allow. This instance's 4 have not
been traced.

### `bugs/`

| target | here | Gillian-C |
| --- | --- | --- |
| `byte-cursor-ub` | Failure: "Couldn't satisfy postcondition" on 1 of 11 paths | the same |
| `string-bug` | Failure, in under a second, on all 4 paths (3; 1): "Couldn't satisfy postcondition". The string's block is 8 bytes longer than `logic/StringStruct.gil` states (`bytes[1]` in `bugs/string.h`). Read through that predicate, the string's length is 8 more than the one stored, so its array ends in those 8 undefined bytes, and its last element, which `valid_aws_string_ptr` states is 0, is undefined | no answer in 30 minutes |
| `header-bug` | Failure: "Couldn't assert (! ({{ "long", 0i }} == {{ "long", 0i }}))" on both paths of its first test, Gillian-C's error. Its second test, a `NULL` buffer, ends "Vanished" | the same error, on its one test |

The `bugs/` files are Gillian-C's, with the edits this suite makes to the same specifications.

## Lemmas

`make lemma LEMMA=<name>` checks one lemma's proof. `--no-lemma-proof`, which every other target
passes, checks the lemmas that have a proof and takes the others as stated.

- **The 16 lemmas with a proof.** 15 verify with Gillian-C's paths:
  `FirstProjAppendPair`, `FirstProjConcatSplit`, `FirstProjFunction`,
  `FirstProjToUtf8MapPairCompat`, `InListToUtf8`, `ListToSetFunction`, `ListToSetUnion`,
  `NotInListToUtf8`, `ProduceListToSet`, `UniqueConcatSplitNotInSuffix`,
  `toUtf8PairMapAppendPair` (2 paths each), `edk_array_list_data_is_freeable` (1; 2),
  `optBytesConcat` (4), `toUtf8PairMapInjective` (11), `valid_aws_byte_cursor_ptr_facts` (3).
- **`array_list_content_pref_is_array` does not verify** (2 failing paths; Gillian-C: 2
  successful).
  - Its conclusion, `ARRAY(#data, char, #size, #something)` over a run of edk structures, is not
    consumed: "an array read through cells at a symbolic width".
  - At a literal width it would still fail: the structures hold pointers, and a `char` array's
    elements are integers or undefined. A true statement would need a resource for a window of
    any content, which this logic does not have.
  - It is applied only by its own proof and by `edk_array_list_data_is_freeable`'s, so that
    lemma verifies given it. No procedure applies either, and no verified procedure rests on
    them.
- **Taken as stated, without a proof** (as in Gillian-C): `toUtf8Injective`,
  `CElementNonEmptyPositiveLength` (its proof is commented out), `CElementsShift`,
  `IElementsShift`, `ElementsShift`, `IntegerLtPlusOneLe`, `DestructList`.
  `empty_edk_array_list_is_valid` (`array_list.c`) is in a plain comment, so it is not a lemma.
- **Axiomatic specifications, trusted** (as in Gillian-C): `aws_cryptosdk_edk_list_clear`,
  `aws_array_list_ensure_capacity`, `aws_array_list_set_at`, `aws_array_list_push_back`,
  `aws_hash_table_clear`, `aws_hash_table_put`.

## The edits, by cause

`diff -ru Gillian-C/examples/amazon Gillian-C3/examples/amazon` shows them: 209 lines over
the `.c`, `.h` and `.gil` files outside `bugs/`, counting the lines `diff` marks on either side
(165 here, 44 in Gillian-C's). Sites per file of the main files (the copies in `bugs/` carry the
same edits), predicate definitions included:

| file | permission | a local's predicate | defined bytes | range | alignment | unsigned 32-bit | string header |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `allocator.c` | 1 | | | | | | |
| `base.c` | 1 | | | | 2 | | |
| `byte_buf.c` | 63 | | 2 | | 2 | 1 | |
| `ec.c` | 28 | 1 | | | | | |
| `edk.c` | 2 | | | | | | |
| `hash_table.c` | 8 | | | | | | |
| `header.c` | 28 | | | 4 | | 1 | |
| `string.c` | 2 | | | | | | |
| `logic/ByteLogic.gil` | | | | | | 1 | |
| `logic/StringStruct.gil` | | | | | | | 1 |

1. **Permission.** A block's permission is stated once, by its own assertion.
   - A specification states `PERM(p, level)` for each block it touches whose permission no
     `MALLOCED` or `-m>` states: cursors, buffers seen through cursors, structures inside
     others, locals and the allocator (`default_allocator`).
   - It is stated outside the window predicates (`optBytes`, `writable_memory`, the cursor),
     since two windows can lie on one block.
   - The level is the one the code needs: 1 to read, 2 to write, `Freeable` for a local.
   - The postcondition gives it back.
   - A range that may be empty states `optPerm(pointer, least; level)` (`base.c`): the
     permission of the pointer's block, unless the pointer is `NULL`.
   - A loop invariant states `PERM`, not `optPerm`, where the pointer is known not to be `NULL`
     (`aws_cryptosdk_hdr_parse`'s buffer). An invariant holding a predicate with several cases
     is not normalised, and in an unnormalised invariant a predicate without parameters
     (`any_aws_last_error()`) cannot be matched.
2. **A local passed to a callee.** A local that a loop passes to a callee is stated in the loop
   invariant by the predicate that callee's precondition names. So `length` in
   `aws_cryptosdk_enc_ctx_deserialize` is `writable_memory(#lengthPtr, 2, …)`, as
   `aws_byte_cursor_read_be16` asks, where Gillian-C's invariant has
   `ARRAY(#lengthPtr, int16, 1, [ #trash ])`. With Gillian-C's text the call's match folds
   `writable_memory` over that array, and the fold branches on whether the element `#trash` is
   undefined, which it may be here and cannot be in Gillian-C's memory. The matcher continues
   each branch with the bytes it read (`../../FINDINGS.md` §1.26), and the procedure verifies,
   with 38 paths over its three specifications where this text gives 22. So `length` keeps this
   text.
3. **Defined bytes.** An `ARRAY`'s elements may be undefined, so a specification that reads
   bytes and states their values states them defined (`../defined/README.md`). The cursor
   predicate `valid_aws_byte_cursor_ptr` states its bytes defined, `ints_in(alpha, 0, 255)`,
   and `aws_byte_cursor_read`'s postcondition the bytes it copies, `ints_in(#data, 0, 255)`.
   Without the fact, a read of a byte has a branch on which it is undefined, and the cursor
   readers' postconditions fail there. A specification that gives the bytes back as a plain
   `ARRAY` does not restate it.
4. **Range.** `aws_cryptosdk_algorithm_ivlen` and `_taglen` take a `uint16_t`, so their
   specifications state `0 <= #alg_id <= 65535` beside `int(#alg_id)`.
5. **Alignment.** `_be16` and `_be32` dereference `var` as a `uint16_t` and a `uint32_t`.
   `aligned_int16(#var)` and `aligned_int32(#var)` (`base.c`, each an `ARRAY` of no elements)
   state that alignment, which a `char` array does not.
6. **Unsigned 32-bit values.** A 32-bit cell holds the signed representative of an unsigned
   value. `u32_rep(u; r)` (`logic/ByteLogic.gil`) states it, in `_be32`'s postcondition and in
   `aws_cryptosdk_hdr_parse`'s, for the frame length. `header_struct`'s `frame_len` is the
   field as the memory holds it.
7. **The string's header.** `logic/StringStruct.gil` states the string's block as `malloc`
   gives it: its bound and its permission, with no cell below offset 0.

## Restrictions of generality

- **`optPerm` is keyed on the pointer, not on the length.** An empty range whose pointer is not
  `NULL` holds its block's permission, where Gillian-C asks nothing of an empty range.
  - Keyed on the length, a call whose cursor may or may not be empty would match no case of
    the callee's precondition.
  - No caller in the suite has an empty range whose pointer is outside every block it holds.

## Measured beside Gillian-C

On 2026-12-29, each run alone on one machine (12 cores). The command is the `default`
target's, which verifies the ten files in one process, with the binary called directly;
Gillian-C on its own `examples/amazon/`, with its own flags. Wall-clock time of the whole
command and peak resident memory.

| | `gillian-c` | `gillian-c3` |
| --- | --- | --- |
| the whole suite | 241 s, 1.50 GB | 555 s, 2.69 GB |
| of which compilation, before the first specification | 8.9 s | 11.2 s |

Two more pairs were run that day while the machine had other work: Gillian-C took 253 s and
258 s, Gillian-C3 589 s and 584 s. In all three Gillian-C3 takes about 2.3 times as long.

Per procedure, in the table's two runs: the time from the line that starts each of its
specifications to the line that ends it, summed over its specifications. So each is the tool's
own time on that procedure, without compilation or the other procedures. Each procedure named
has as many paths on both tools.

| procedure | paths | `gillian-c` | `gillian-c3` |
| --- | --- | --- | --- |
| `aws_cryptosdk_hdr_parse` | 214 | 165.1 s | 413.3 s |
| `aws_cryptosdk_enc_ctx_deserialize` | 22 | 35.4 s | 73.8 s |
| `parse_edk` | 22 | 19.5 s | 23.3 s |
| `aws_cryptosdk_hdr_clear` | 18 | 7.1 s | 27.7 s |
| the other procedures and the lemmas | | 4.6 s | 5.5 s |
