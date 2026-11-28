# `calloc`

`runtime/stdlib_archi64_verif.gil` specifies `calloc` for verification, which trusts the
specification. These programs run its body, which `runtime/stdlib_archi64_non_verif.gil` shares,
with `wpst`, to show the specification true of it:

| program | expected outcome |
| --- | --- |
| `calloc_zeroed.c` | passes: the zeros read back, the last byte is inside the block, `free` succeeds, for a size of 12, a symbolic size of 2 to 8, and 0 |
| `calloc_past_end.c` | fails at the read: the block ends at `n * sz` |
| `calloc_empty_read.c` | fails at the read: a block of zero bytes has none |

    dune exec -- gillian-c3 wpst Gillian-C3/examples/calloc/<program>.c -l disabled
