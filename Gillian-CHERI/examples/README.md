# Programs of the instance

Each directory is a suite. Its table `expected` gives the ending of every program,
and `scripts/testPrograms.sh` runs them against it.

`permissions/`, `runtime/`, `specifications/` and `symbolic/` are written by hand, in
GIL. They check the instance itself: the tests on a capability's permissions, which
no compiled program reaches, the procedures of `runtime/`, and the mode `verify`.
They are not an evaluation on C programs.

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

`compiled/` holds C programs and the GIL that a compiler printed for them; no GIL file
there is edited by hand. Its `README.md` gives their sources and licences, and the
compiler. The script counts their runs apart from those of the instance's checks. Before
it runs them it compares each of their calls with the procedures of `runtime/`, by name
and by number of arguments, since the engine says nothing of a call that does not fit.
