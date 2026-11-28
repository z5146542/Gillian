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

The third matters because a path that ends without a result prints no marker.

### Verified

Paths per test (`;` between tests), Gillian-C3 / Gillian-C:

| procedure | paths | why they differ |
| --- | --- | --- |
| `is_known_type` | 3 / 3 | |
| `aws_cryptosdk_algorithm_is_known` | 1; 11 / 1; 11 | |
| `aws_cryptosdk_algorithm_ivlen` | 1; 1 / 1; 1 | |
| `aws_cryptosdk_algorithm_taglen` | 1; 1 / 1; 1 | |
| `aws_byte_buf_init` | 2 / 2 | |
| `aws_byte_cursor_advance` | 20 / 10 | the result slot, `writable_longs(#res, 2)`, is defined or undefined; every path splits in two where the result is copied into it |
| `aws_byte_cursor_read_and_fill_buffer` | 10; 8 / 6 | one test per case of `optPerm` for the cursor's buffer. In each, Gillian-C's outcomes for each of the destination's two shapes (empty or full; see the restrictions below). When the cursor's buffer is `NULL` the cursor is empty, so there is no successful read: 8 |
| `aws_string_new_from_array` | 2; 1 / 2 | a test for `bytes == NULL`, where only the empty string can be made |
| `aws_cryptosdk_hdr_clear` | 32 / 18 | `valid_aws_byte_buf` is `nounfold` (proof hints, below). The header predicate then has 32 definitions where Gillian-C's has 18; the 14 extra combine a buffer that is a pointer with a `NULL` allocator, which is infeasible and is ruled out only when `valid_aws_byte_buf` is unfolded |

### Not verified

- **`aws_string_destroy`, `aws_byte_buf_clean_up`, `aws_byte_cursor_read`.** The body tests a
  pointer against `NULL` that points into a block whose bound the specification does not own:
  - `str->allocator` and `buf->allocator`, the allocator;
  - `slice.ptr`, the cursor's buffer.

  The memory answers such a test from the block's bound alone, and without the bound it fails
  (`Valid_pointer_no_bound`).
- **`aws_byte_cursor_read_u8`, `_be16`, `_be32`.** The postcondition states that each byte
  read is a byte (`isByte`), which the cursor's `ARRAY` of `char` does not state: an `ARRAY`'s
  elements carry no range. A byte of such an array may also be part of a pointer. A 16- or
  32-bit read that meets one gives an undefined value.
- **`parse_edk`.** It exceeds 4 GB of memory.
- **`aws_cryptosdk_enc_ctx_deserialize`, `aws_cryptosdk_hdr_parse`.** They do not finish:
  `aws_cryptosdk_enc_ctx_deserialize` exceeds 4 GB, and `aws_cryptosdk_hdr_parse` gives no
  answer within nine minutes.

### `bugs/`

| target | here | Gillian-C |
| --- | --- | --- |
| `byte-cursor-ub` | Failure: "Couldn't satisfy postcondition" on 2 of 22 paths | 1 of 11 |
| `string-bug` | Failure, in under a second, on every path. The string's block is 8 bytes longer than `logic/StringStruct.gil` states (`bytes[1]` in `bugs/string.h`). Consuming the string's bytes runs into those 8 undefined bytes: "array over memory holding undefined bytes" | no answer in 30 minutes |
| `header-bug` | Failure: "Couldn't assert (! ({{ "long", 0i }} == {{ "long", 0i }}))" on both paths of its first test, Gillian-C's error. Its second test, a `NULL` buffer, ends "Vanished" | the same error, on its one test |

The `bugs/` files are Gillian-C's, with the edits this suite makes to the same specifications.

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
2. **Undefined memory.** An `ARRAY` does not describe undefined memory.
   - `writable_memory` has a case `UNDEFS(pointer, length)`.
   - `writable_longs`, `writable_ints` and `writable_shorts` (`base.c`) describe a slot that
     is defined or undefined. They replace `ARRAY(…, #trash)` for the result slot of
     `aws_byte_cursor_advance`, the edks of `parse_edk` and of the header's loop, and the
     locals of the encryption context's loop.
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
  - *Side effect:* the infeasible definitions of `aws_cryptosdk_hdr_clear`'s table row, also
    seen as an extra path of `aws_byte_buf_clean_up`.
- **`parse_edk`'s `unfold IElement(#content, #l1, 2)` and `unfold IElement(#content, #l1 + #l2,
  1)`** give no out-parameters, where Gillian-C's give `#rf1, #rel1` and `#rf2, #rel2`.
  - *Cause:* given out-parameters are compared with the predicate found by their syntax.
  - *Engine message:* "Unfold of IElement: the out-parameter #rf1 was given, but the predicate
    found has {{ }} there".
