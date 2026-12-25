# Programs of the instance

Each directory is a suite. Its table `expected` gives the ending of every program,
and `scripts/testPrograms.sh` runs them against it.

`permissions/`, `runtime/`, `specifications/` and `symbolic/` are written by hand, in
GIL. They check the instance itself: the tests on a capability's permissions, which
no compiled program reaches, the procedures of `runtime/`, and the mode `verify`.
They are not an evaluation on C programs.

`compiled/` holds C programs and the GIL that a compiler printed for them; no GIL file
there is edited by hand. Its `README.md` gives their sources and licences, and the
compiler. The script counts their runs apart from those of the instance's checks. Before
it runs them it compares each of their calls with the procedures of `runtime/`, by name
and by number of arguments, since the engine says nothing of a call that does not fit.
