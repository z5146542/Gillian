# Programs of the instance

Each directory is a suite. Its table `expected` gives the ending of every program,
and `scripts/testPrograms.sh` runs them against it.

`permissions/`, `runtime/`, `specifications/` and `symbolic/` are written by hand, in
GIL. They check the instance itself: the tests on a capability's permissions, which
no compiled program reaches, the procedures of `runtime/`, and the mode `verify`.
They are not an evaluation on C programs.

A suite from elsewhere is a directory with a `README.md` of its own, which names
its source, commit and licence.
