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
| `aws_byte_cursor_advance` | 20 / 10 | the result slot, `writable_longs(#res, 2)`, is defined or undefined; every path splits in two where the result is copied into it |
| `aws_byte_cursor_read_and_fill_buffer` | 10; 8 / 6 | one test per case of `optPerm` for the cursor's buffer. In each, Gillian-C's outcomes for each of the destination's two shapes (empty or full; see the restrictions below). When the cursor's buffer is `NULL` the cursor is empty, so there is no successful read: 8 |
| `aws_string_new_from_array` | 2; 1 / 2 | a test for `bytes == NULL`, where only the empty string can be made |
| `aws_byte_buf_clean_up` | 2; 4 / 1; 2 | the test with a `NULL` allocator has one extra path, where the buffer is a pointer: infeasible, and ruled out only by unfolding `valid_aws_byte_buf` (proof hints, below). In the other test, the path that releases the buffer splits by the buffer's shape: content empty, full, or partly full, since an empty `ARRAY` or `UNDEFS` owns nothing |
| `aws_byte_cursor_read` | 7; 1; 5; 1 / 4 | one test per pair of `optPerm` cases. A `NULL` destination forces length 0, and a `NULL` buffer allows no successful read. Each read of length above 0 is taken once for a defined destination (`ARRAY`) and once for an undefined one (`UNDEFS`) |
| `aws_byte_cursor_read_u8`, `_be16`, `_be32` | 3; 2 / 3 | the first test has Gillian-C's paths; the second, for a `NULL` cursor buffer, has only the two failing reads |
| `aws_cryptosdk_hdr_clear` | 32 / 18 | `valid_aws_byte_buf` is `nounfold` (proof hints, below). The header predicate then has 32 definitions where Gillian-C's has 18; the 14 extra combine a buffer that is a pointer with a `NULL` allocator, which is infeasible and is ruled out only when `valid_aws_byte_buf` is unfolded |
| `parse_edk` | 132 / 22 | Every path splits in two at `memset(edk, 0, 96)`, where `writable_longs(#edk, 12)` is defined or undefined. After that, each of the edk's three byte buffers takes one of three shapes where Gillian-C's takes two: empty, filled, or filled with a `NULL` buffer. The third is infeasible, and is ruled out only by unfolding `valid_aws_byte_buf`: it appears where `unfold_all valid_aws_byte_buf_ptr` splits the buffer field into a pointer or `NULL`. So 2 × 3^3 = 54 successful paths against 2^3 = 8, and 2 × 39 paths that end short of data against Gillian-C's 14: the same shapes, with the third beside every filled buffer |
| `aws_cryptosdk_enc_ctx_deserialize` | 274; 128; 128 / 18; 2; 2 | The loop's locals (`length`, the four structure-return and cursor slots, `was_created`) are each stated by a predicate with a defined and an undefined case. Every path that leaves the function frees them, and each free unfolds its local's predicate, splitting the path once per local |
| `aws_cryptosdk_hdr_parse` | 356; 2 / 214 | below |

`aws_cryptosdk_hdr_parse`'s first test ends in 304 `s` and 52 `v`, against Gillian-C's 210 `s`
and 4 `v`. Its second test, a `NULL` buffer (`optPerm`), has 2 paths that Gillian-C runs within
its one test. Paths by the header's definition and that of its encrypted data keys,
Gillian-C3 / Gillian-C:

| header | keys | paths | why they differ |
| --- | --- | --- | --- |
| complete | complete | 64 / 8 | Where the procedure unfolds the iv's and the authentication tag's byte buffers (`header.c`, before its successful return), each buffer field is a pointer or `NULL`, since `valid_aws_byte_buf` is `nounfold` (proof hints). The frees at the return split again on the loop's `edk`, stated as `writable_longs(#edktemp, 12)` (cause 2). So 8 × 2 × 2 × 2. The 48 paths with a `NULL` iv or tag buffer are 48 of the `v` |
| incomplete | complete | 64 / 16 | the paths whose iv read fails split in the same way where `SHORT_BUF` unfolds the iv's byte buffer, and again at the frees: 16 × 2 × 2 |
| incomplete | incomplete | 68 / 68 | |
| incomplete | not reached | 18 / 20 | Gillian-C's 2 extra paths have a `NULL` buffer: the second test here |
| malformed | complete | 80 / 40 | the frees at the return, as above |
| malformed | malformed | 8 / 8 | 4 of them `v`, in both |
| malformed | not reached | 54 / 54 | |

Each `v` is an infeasible path, in both tools.
- **How it vanishes.** The postcondition does not match the path. The matcher's recovery then
  unfolds a predicate the state holds, and no definition of that predicate is consistent with
  the state, so no state is left to check.
- **The 48** hold a byte buffer of positive capacity whose buffer is `NULL`.
- **The 4** read the count of encrypted data keys with fewer than two bytes left. The
  precondition's malformed-keys predicate (`BRawEncryptedDataKeys`) does not allow this.
  Gillian-C's 4 `v` are the same paths.

Infeasible paths also end in `s`, in both tools: 8 of the 16 successful complete paths (4 of
Gillian-C's 8) hold a key list whose data is `NULL` though it holds keys. `header_struct` does
not rule that out.

Some broken postconditions give `v` on a path: its check returns no state, which Gillian counts
as success. Every such control still fails on its other paths. The paths:
- `aws_byte_buf_clean_up`'s path above with the `NULL` allocator;
- four paths of `aws_byte_cursor_read_and_fill_buffer` under its third case;
- one path each of `aws_byte_cursor_read_u8`, `_be16` and `_be32` under their first case.

All are infeasible, and each ends in `s` in the intact run.
- **The last seven** take `invalid_read`'s third case, a cursor longer than 2147483647.
  `valid_aws_byte_cursor_ptr` rules that out (its cases have length 0, or at most 2147483647),
  but it is `nounfold`, so the path runs. These are two paths in each test of
  `read_and_fill_buffer`, and in each of the other three the path of the second test (a `NULL`
  buffer).
- **Why they end in `v`.** The broken case fails on an assertion over a variable, which the
  matcher tries to fix, and its recovery unfolds `valid_aws_byte_cursor_ptr`, none of whose
  definitions holds (`../../FINDINGS.md`, 1.16).
- **An infeasible path need not end in `v`.** In `_u8`'s first test, where the buffer is a
  pointer, the same infeasible path gives `f`. It fails on the return value alone, which the
  matcher does not try to fix, so no recovery runs.

### `bugs/`

| target | here | Gillian-C |
| --- | --- | --- |
| `byte-cursor-ub` | Failure: "Couldn't satisfy postcondition" on 2 of 22 paths | 1 of 11 |
| `string-bug` | Failure, in under a second, on every path. The string's block is 8 bytes longer than `logic/StringStruct.gil` states (`bytes[1]` in `bugs/string.h`). Consuming the string's bytes runs into those 8 undefined bytes: "array over memory holding undefined bytes" | no answer in 30 minutes |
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
    elements are integers. A true statement would need a resource for a window of any content,
    which this logic does not have.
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

`diff -ru Gillian-C/examples/amazon Gillian-C3/examples/amazon` shows them. Sites per file of
the main files (the copies in `bugs/` carry the same edits), predicate definitions included:

| file | permission | undefined memory | range | alignment | unsigned 32-bit | string header |
| --- | --- | --- | --- | --- | --- | --- |
| `allocator.c` | 1 | | | | | |
| `base.c` | 1 | 4 | | 2 | | |
| `byte_buf.c` | 63 | 2 | | 2 | 1 | |
| `ec.c` | 28 | 6 | | | | |
| `edk.c` | 2 | | | | | |
| `hash_table.c` | 8 | 1 | | | | |
| `header.c` | 28 | 2 | 4 | | 1 | |
| `string.c` | 2 | | | | | |
| `logic/ByteLogic.gil` | | | | | 1 | |
| `logic/StringStruct.gil` | | | | | | 1 |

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
2. **Undefined memory.** An `ARRAY` does not describe undefined memory.
   - `writable_memory` has a case `UNDEFS(pointer, length)`.
   - `writable_longs`, `writable_ints` and `writable_shorts` (`base.c`) describe a slot that
     is defined or undefined. They replace `ARRAY(…, #trash)` for the result slot of
     `aws_byte_cursor_advance`, the edks of `parse_edk` and of the header's loop, and the
     locals of the encryption context's loop.
   - A local that a loop passes to a callee is stated in the loop invariant by the predicate
     that callee's precondition names. So `length` in `aws_cryptosdk_enc_ctx_deserialize` is
     `writable_memory(#lengthPtr, 2, …)`, as `aws_byte_cursor_read_be16` asks.
   - `valid_aws_byte_buf`'s buffer is `MALLOCED(buffer, capacity)`, its content
     `ARRAY(buffer, char, length, content)`, and its tail
     `UNDEFS(buffer p+ length, capacity - length)`, which `malloc` leaves undefined.
3. **Range.** `aws_cryptosdk_algorithm_ivlen` and `_taglen` take a `uint16_t`, so their
   specifications state `0 <= #alg_id <= 65535` beside `int(#alg_id)`.
4. **Alignment.** `_be16` and `_be32` dereference `var` as a `uint16_t` and a `uint32_t`.
   `aligned_int16(#var)` and `aligned_int32(#var)` (`base.c`, each an `ARRAY` of no elements)
   state that alignment, which a `char` array does not.
5. **Unsigned 32-bit values.** A 32-bit cell holds the signed representative of an unsigned
   value. `u32_rep(u; r)` (`logic/ByteLogic.gil`) states it, in `_be32`'s postcondition and in
   `aws_cryptosdk_hdr_parse`'s, for the frame length. `header_struct`'s `frame_len` is the
   field as the memory holds it.
6. **The string's header.** `logic/StringStruct.gil` states the string's block as `malloc`
   gives it: its bound and its permission, with no cell below offset 0.

## Restrictions of generality

- **`aws_byte_cursor_read_and_fill_buffer`'s precondition** adds
  `(#dest_length == 0) || (#dest_length == #dest_capacity)`.
  - A buffer's content and its undefined tail are separate assertions (cause 2), so a buffer
    whose content is partly defined in any other shape is not described.
  - Every caller in the suite passes one of these two shapes.
- **`optPerm` is keyed on the pointer, not on the length.** An empty range whose pointer is not
  `NULL` holds its block's permission, where Gillian-C asks nothing of an empty range.
  - Keyed on the length, a call whose cursor may or may not be empty would match no case of
    the callee's precondition.
  - No caller in the suite has an empty range whose pointer is outside every block it holds.

## Proof hints

- **`valid_aws_byte_buf` is `nounfold`.**
  - *Cause:* the undefined tail (cause 2) multiplies the definitions of the header predicates
    that hold three byte buffers. The time to the first test goes from 88 s to 4.4 s.
  - *Side effect:* a byte buffer that is a pointer beside a `NULL` allocator, or a `NULL`
    buffer of positive capacity, is ruled out only when `valid_aws_byte_buf` is unfolded. Such
    infeasible states account for:
    - `aws_cryptosdk_hdr_clear`'s 14 extra definitions;
    - one extra path of `aws_byte_buf_clean_up`;
    - `parse_edk`'s third buffer shape;
    - `aws_cryptosdk_hdr_parse`'s 48 `v` with a `NULL` iv or tag buffer, and 32 of its `s`.
      With `valid_aws_byte_buf` unfoldable, its first test ends in 272 `s` and 4 `v`, in
      587 s against 478 s.
