# Programs compiled from C

Each directory has programs in C, the GIL that the compiler printed for them, and a
table `expected` with each program's ending. `scripts/testPrograms.sh` runs them.

| directory | programs | what they are | source |
| --- | --- | --- | --- |
| `paper` | 10 | the programs of the paper's evaluation | 1 |
| `paper_twins` | 10 | the same, with one change each that turns the ending round | 1, changed |
| `inputs` | 30 | the paper's faults with symbolic inputs, and pointers by address and by cast | written here |
| `earlier_instance` | 11 | the other programs of the paper's instance | 1 |
| `cheri_c_tests/as_written` | 5 | an outside test suite, unchanged | 2 |
| `cheri_c_tests/adapted` | 5 | programs of that suite, changed | 2, changed |
| `undefined_stored` | 30 | the store of a value that nothing has set | written here |
| `undefined_copied` | 6 | copies of such a value | written here |

The two directories of the outside suite are never counted together: the adapted
programs are not the suite's.

A program `NAME_twin` has one change that makes it fail where `NAME` holds, or the
other way round. It comes from `NAME.c` with `-DTWIN`. In `paper_twins` each has a
file of its own, since the paper's files stay as they are.

## Compiling again

The compiler is `c2gil`, on the branch `goto2gil` of https://github.com/z5146542/esbmc.
The files here are printed by its commit `0f3c4c0fb`. No `.gil` is edited by hand:

    C2GIL=<compiler> Gillian-CHERI/examples/compiled/compile.sh

prints all of them again, and `git diff` shows what changed. A change of the
interface of a procedure in `runtime/` needs the matching compiler, and this print
in the same commit. That branch also has the tests of the compiler, in
`regression/c2gil-run/`, which use `compile.sh` and `testPrograms.sh`.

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

The files below keep the notice at their head. It is repeated here for the GIL
compiled from them, `paper_twins/libc_*` included. In `int64math.c`, `uint64math.c`
and `uintcapmath.c` the text has "one" where the others have "source".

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
