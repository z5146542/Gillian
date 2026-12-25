# Gillian-CHERI

An instance of Gillian for C on a CHERI machine, where every pointer is a capability: it
has a tag, bounds and permissions beside its address, and each access is checked against
them. It runs a program with known values (`exec`), or with symbolic inputs (`wpst`), and
it checks specifications (`verify`), which are written in GIL today. `act` is not offered.
With `-a` it takes a GIL file in place of a C one; what it says of capabilities is claimed
for compiled C alone, since a GIL file can write out any capability.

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

A warning of the compiler goes to standard error, and the run goes on.

## Where things are

- `lib/`: the memory, on the shared package `cse-memory`, and the front end,
  `ParserAndCompiler.ml`.
- `runtime/`: the procedures in GIL that a compiled program calls, for C's operators, for
  `malloc`, `memcpy` and the like, and for the functions of `cheriintrin.h`.
- `examples/`: programs with their expected endings. `scripts/testPrograms.sh` runs them,
  and needs the compiler.
- `test/`: unit checks in OCaml, run by `dune runtest`. They need no compiler.
