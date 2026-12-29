# Programs of the instance

Each directory is a suite. Its table `expected` gives the ending of every program, and
`scripts/testPrograms.sh` runs them against it. The programs are in C, and the compiler
`c2gil`, which the instance's `README.md` names, translates them at every run. What it
prints is not kept here.

The first six suites check the instance itself, and the script counts their runs apart.
They are not an evaluation on C programs.

| directory | programs | what they are | source |
| --- | --- | --- | --- |
| `permissions` | 9 | one right of a capability each, and its check | written here |
| `runtime` | 109 | the procedures of `runtime/` | written here |
| `specifications` | 12 | specifications, in GIL, for the mode `verify` | written here |
| `annotated` | 72 | specifications in the comments of C files, for `verify` | written here |
| `annotated_refused` | 53 | annotations that the instance refuses, one in each | written here |
| `on_trust` | 6 | what a proof can take on trust, and the line that the run prints for it | written here |
| `paper` | 10 | the programs of the paper's evaluation | 1 |
| `paper_twins` | 10 | the same, with one change each that turns the ending round | 1, changed |
| `inputs` | 35 | the paper's faults with symbolic inputs, a bound that is an input, and pointers by address and by cast | written here |
| `earlier_instance` | 11 | the other programs of the paper's instance | 1 |
| `cheri_c_tests/as_written` | 5 | an outside test suite, unchanged | 2 |
| `cheri_c_tests/adapted` | 5 | programs of that suite, changed | 2, changed |
| `undefined_stored` | 30 | the store of a value that nothing has set | written here |
| `undefined_copied` | 6 | copies of such a value | written here |

The two directories of the outside suite are never counted together: the adapted
programs are not the suite's.

A program is `NAME.c`. `NAME_twin` has one change that makes it fail where `NAME` holds, or
the other way round: it is `NAME.c` with `-DTWIN`, `NAME_twin2` is `NAME.c` with `-DTWIN2`,
and `NAME_wayN` is `NAME.c` with `-DWAY=N`. In `paper_twins` each has a file of its own,
since the paper's files stay as they are. A line `options:` of a table gives further
options of the compiler.

Before it runs a directory, the script compares each call that the compiler printed with
the procedures of `runtime/`, by name and by number of arguments, since the engine says
nothing of a call that does not fit. A change of the interface of a procedure there needs
the matching compiler. The tables give the endings with the compiler's commit
`b95dd6561`; its own tests are on its branch, in `regression/c2gil-run/`, and use the
script.

## Specifications

Those of a C file are in its comments, and the instance's `README.md` says what they mean.
The files `*_twin` of `annotated` keep the specification and have a fault in the C, but for
`segments_twin`, `widths_twin` and `unsigned_negative`, whose claims are false. `steps`,
`invariants`, `loop_shapes` and `parts` have annotations in the bodies too, and `loops` has a
loop without an invariant.

Nothing in `annotated` is taken on trust. A program of `on_trust` rests on something
that is not checked, false in three of them, and the run has to say so: a success there is
no proof.

The files of `specifications/` are GIL, written by hand and run with `-a`. They reach what
an annotation cannot name, such as one field of a capability.

A specification in `specifications/` may use the predicates of `runtime/logic_cap.gil`,
which are for `verify`: under `wpst` the engine matches no predicate of a file.
Under `verify` every block has a permission level, in a program with a global object and
in one without, so one text serves a procedure in both. The precondition states it with
`<perm>` for a block that the procedure loads from (at least 1), stores to (at least 2)
or frees (3).

It also states what a cell holds. A capability is there in the memory's form; one in the
program's form is refused by name, and `i__whole` gives both forms. A value that is a
variable of which nothing is known is refused by the engine. A field of a capability may
be a variable of a stated type, the tag too, at any place: the memory then learns what the
place says of it. To say that a variable is false, write `(#t == false)`, as the engine
refuses `(! #t)`.

The files `*_bug` and `level_low` are false, and every specification in them has to fail.

## Sources

1. **The paper's instance**, https://github.com/z5146542/CHERI-C-Gillian at `da46749`,
   directories `examples/c_code` and `examples/violations`. Two files differ from it:
   `paper/libc_memmove.c` is the version of the paper's artefact, which has the
   notice of its source, `libc/libc_memmove.c` of the suite below; and
   `paper/cheri_c_test.h`, which derives from the suite's header, has that header's
   notice again.
2. **`cheri-c-tests`**, https://github.com/CTSRD-CHERI/cheri-c-tests at
   `46e40cae1529df6f135ffdb5f5db9dfb616e9c5c`. `NAME.c` is the suite's
   `clang-purecap/clang_purecap_NAME.c`. `header/` has the two headers of the suite
   and `uintcapmath.c`, which two programs include. `framework/` replaces the suite's
   own harness, which goes on after a trap; here a trap ends the run.
   - In `adapted/`, `NAME.patch` is the change to the suite's file, `NAME.reasons`
     has a reason for each changed line, and `NAME.not-shown` says what the changed
     program no longer shows. `output-load` is a second program from `output`.
   - `clang_purecap_union_struct.c` would run too, and is not here: it has no notice,
     and the suite has no licence file.

## Licences

The files below have the notice at their head; `paper_twins/libc_*` include four of
them. In `int64math.c`, `uint64math.c` and `uintcapmath.c` the text has "one" where the
others have "source".

- Copyright (c) 2012-2015 David Chisnall: `array`, `null`, `union`,
  `clang_purecap_null`, `libc_memcpy`, `libc_memmove`
- Copyright (c) 2015 David Chisnall: `capcmp`, `input`, `output`, `output-load`,
  `libc_malloc`, `libc_string`, `cheri_c_test.h`
- Copyright (c) 2015 SRI International: `int64math`, `uint64math`, `uintcapmath`
- Copyright (c) 2016 SRI International: `cheri_c_testdecls.h`
- Copyright (c) 2017 Alex Richardson: `byval_args`

    All rights reserved.

    This software was developed by SRI International and the University of
    Cambridge Computer Laboratory under DARPA/AFRL contract (FA8750-10-C-0237)
    ("CTSRD"), as part of the DARPA CRASH research programme.

    Redistribution and use in source and binary forms, with or without
    modification, are permitted provided that the following conditions
    are met:
    1. Redistributions of source code must retain the above copyright
       notice, this list of conditions and the following disclaimer.
    2. Redistributions in binary form must reproduce the above copyright
       notice, this list of conditions and the following disclaimer in the
       documentation and/or other materials provided with the distribution.

    THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS'' AND
    ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
    IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
    ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR CONTRIBUTORS BE LIABLE
    FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
    DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS
    OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
    HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
    LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY
    OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
    SUCH DAMAGE.

The other files of `paper` and `earlier_instance`, and what derives from them in
`paper_twins` and `inputs`:

    BSD 3-Clause License

    Copyright (c) 2022, The Gillian Platform
    All rights reserved.

    Redistribution and use in source and binary forms, with or without
    modification, are permitted provided that the following conditions are met:

    1. Redistributions of source code must retain the above copyright notice, this
       list of conditions and the following disclaimer.

    2. Redistributions in binary form must reproduce the above copyright notice,
       this list of conditions and the following disclaimer in the documentation
       and/or other materials provided with the distribution.

    3. Neither the name of the copyright holder nor the names of its
       contributors may be used to endorse or promote products derived from
       this software without specific prior written permission.

    THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
    AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
    IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
    DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
    FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
    DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
    SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
    CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
    OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
    OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

The rest is under the licence of this repository.
