# `calloc`

The runtime's `calloc` (`runtime/stdlib_archi64.gil`) has one body for every mode and no
specification: an allocation and one store of zeros, or `NULL` where the product of its
arguments does not fit in a `size_t`. These programs run it with `wpst`.
`../verification/checks/zeros_any_size.c` runs it under `verify`, and
`../concrete/pass/calloc_sizes.c` under `exec`.

| program | expected outcome |
| --- | --- |
| `calloc_zeroed.c` | passes: the zeros read back, the last byte is inside the block, `free` succeeds, for a size of 12, a symbolic size of 2 to 8, and 0 |
| `calloc_past_end.c` | fails at the read: the block ends at `n * sz` |
| `calloc_empty_read.c` | fails at the read: a block of zero bytes has none |

    dune exec -- gillian-c3 wpst Gillian-C3/examples/calloc/<program>.c -l disabled
