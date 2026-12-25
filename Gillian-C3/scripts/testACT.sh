#!/usr/bin/env bash
# Runs Gillian-C3's bi-abduction examples (examples/act/PORT.md): Gillian-C's six
# examples/act programs and the small programs of examples/act/table/ and
# examples/act/stacks/, each with act at the default --bi-unroll and at
# --bi-unroll 2. Each run's numbers of tests, success specifications and bug
# specifications, per procedure, and the stack it ran on, are compared with
# those recorded in examples/act/expected.txt; with --cuts, the runs under
# --assume-aligned --assume-level --assume-no-wrap are compared with
# examples/act/expected-cuts.txt, and with --full-stack the runs on the full
# stack with examples/act/expected-full.txt.
#
# A run fails if gillian-c3 exits non-zero, does not finish within its time
# limit, or reports counts other than the recorded ones. Each run is limited to
# ACT_MEM_KB kilobytes of virtual memory (default 4000000) and ACT_TIMEOUT seconds
# (default 300).
#
# usage: Gillian-C3/scripts/testACT.sh [--all] [--cuts | --full-stack]
#        --all also runs bst.c at --bi-unroll 2, which takes about 4 s and
#        54 MB; the other runs take about 26 s together.
#        --cuts runs with the three flags that cut cases in bi-abduction and
#        checks examples/act/expected-cuts.txt.
#        --full-stack runs every program on the stack with permission levels,
#        which act otherwise keeps for a program with a global variable alone,
#        and checks examples/act/expected-full.txt.
#        GILLIAN_C3=<command> overrides the gillian-c3 this script builds.
set -u

HERE=$(cd "$(dirname "$0")/../examples/act" && pwd)
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
MEM=${ACT_MEM_KB:-4000000}
LIMIT=${ACT_TIMEOUT:-300}

usage() {
  echo "usage: $0 [--all] [--cuts | --full-stack]"
  exit 2
}

all=0
FLAGS=
EXPECTED=$HERE/expected.txt
for arg in "$@"; do
  case "$arg" in
  --all) all=1 ;;
  --cuts)
    [ -z "$FLAGS" ] || usage
    FLAGS="--assume-aligned --assume-level --assume-no-wrap"
    EXPECTED=$HERE/expected-cuts.txt
    ;;
  --full-stack)
    [ -z "$FLAGS" ] || usage
    FLAGS="--full-stack"
    EXPECTED=$HERE/expected-full.txt
    ;;
  *) usage ;;
  esac
done

if [ -n "${GILLIAN_C3:-}" ]; then
  CMD=$GILLIAN_C3
else
  (cd "$ROOT" && dune build ./Gillian-C3/bin/gillian_c3.exe) || exit 1
  CMD=$ROOT/_build/default/Gillian-C3/bin/gillian_c3.exe
fi

WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

status=0
run() {
  local prog=$1 unroll=$2
  local dir out rc got want
  dir=$WORK/$(tr / _ <<<"$prog")-$unroll
  mkdir -p "$dir"
  cp "$HERE/$prog" "$dir/"
  out=$(cd "$dir" && ulimit -v "$MEM" &&
    timeout -k 10 "$LIMIT" $CMD act "$(basename "$prog")" \
      --bi-unroll "$unroll" -l disabled $FLAGS 2>&1)
  rc=$?
  if [ "$rc" -eq 124 ] || [ "$rc" -eq 137 ]; then
    echo "FAIL $prog --bi-unroll $unroll (no result within ${LIMIT} s)"
    status=1
    return
  elif [ "$rc" -ne 0 ]; then
    echo "FAIL $prog --bi-unroll $unroll (exit $rc)"
    status=1
    return
  fi
  got=$({
    awk '/^Proc, GIL Commands/ { p = 1; next } /^Ok 3/ { p = 0 } p' <<<"$out" |
      awk -F', ' -v P="$prog" -v U="$unroll" '{ print P, U, $1, $3, $4, $5 }'
    awk -F', ' -v P="$prog" -v U="$unroll" \
      '/^STACK: / { print P, U, $1 }' <<<"$out"
  } | sort)
  want=$(awk -v P="$prog" -v U="$unroll" '$1 == P && $2 == U' \
    "$EXPECTED" | sort)
  if [ "$got" != "$want" ]; then
    echo "FAIL $prog --bi-unroll $unroll (counts differ from $(basename "$EXPECTED"))"
    diff <(echo "$want") <(echo "$got") | sed 's/^/     /'
    status=1
  else
    echo "ok   $prog --bi-unroll $unroll"
  fi
}

for unroll in 1 2; do
  for prog in table/g.c table/l.c table/s.c table/ll.c table/h.c table/f.c \
    table/m.c table/d2.c table/link.c stacks/no_global.c stacks/global.c \
    stacks/string_literal.c stacks/frees.c stacks/moves.c sll.c dll.c priQ.c \
    kvmap.c sort.c bst.c; do
    if [ "$prog" = bst.c ] && [ "$unroll" = 2 ] && [ "$all" = 0 ]; then
      echo "skip $prog --bi-unroll 2 (run with --all)"
      continue
    fi
    run "$prog" "$unroll"
  done
done

exit $status
