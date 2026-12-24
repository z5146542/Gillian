#!/usr/bin/env bash
# Runs the programs of examples/defined/, which exercise the set of defined lists
# (cse-memory/lib/stacks/Defined.ml), and the two checks of examples/verification/ that
# state ints_in, and compares each run with examples/defined/expected.txt:
#
# - a program verified gives, per procedure, its paths in the order the engine
#   reports them, recorded beside what the Rocq gives: it proves or refutes the
#   procedure's specification. A procedure the Rocq proves with a failed path is
#   a known failure and is marked as such; a procedure the Rocq refutes never
#   holds;
# - a program of bi-abduction (biab_*.c), at --bi-unroll 1, gives per procedure
#   its tests, success specifications and bug specifications, and the stack it
#   ran on.
#
# A run fails if gillian-c3 does not finish within its time limit, exits with a
# status other than its outcome's, or gives an outcome other than the recorded
# one. Each run is limited to DEF_MEM_KB kilobytes of virtual memory (default
# 4000000) and DEF_TIMEOUT seconds (default 300).
#
# usage: Gillian-C3/scripts/testDefined.sh
#        GILLIAN_C3=<command> overrides the gillian-c3 this script builds.
set -u

HERE=$(cd "$(dirname "$0")/../examples/defined" && pwd)
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
EXPECTED=$HERE/expected.txt
MEM=${DEF_MEM_KB:-4000000}
LIMIT=${DEF_TIMEOUT:-300}

if [ -n "${GILLIAN_C3:-}" ]; then
  CMD=$GILLIAN_C3
else
  (cd "$ROOT" && dune build ./Gillian-C3/bin/gillian_c3.exe) || exit 1
  CMD=$ROOT/_build/default/Gillian-C3/bin/gillian_c3.exe
fi

WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

status=0

# The record itself: a failed path where the Rocq proves is marked known, and
# no procedure the Rocq refutes holds.
bad=$(awk '$2 == "verify" {
    failed = ($4 ~ /f/)
    if (failed && $5 == "proves" && $6 != "known") print "     " $0 ": a failure not marked known"
    if (!failed && $5 == "refutes") print "     " $0 ": holds where the Rocq refutes"
    if (!failed && $6 == "known") print "     " $0 ": marked known, but holds"
  }' "$EXPECTED")
if [ -n "$bad" ]; then
  echo "FAIL $(basename "$EXPECTED")"
  echo "$bad"
  status=1
fi

run() {
  local prog=$1 mode=$2
  local dir out rc got want
  dir=$WORK/$(tr / _ <<<"$prog")
  mkdir -p "$dir"
  cp "$HERE/$prog" "$dir/"
  if [ "$mode" = verify ]; then
    out=$(cd "$dir" && ulimit -v "$MEM" &&
      timeout -k 10 "$LIMIT" $CMD verify "$(basename "$prog")" \
        -l disabled --no-lemma-proof 2>&1)
  else
    out=$(cd "$dir" && ulimit -v "$MEM" &&
      timeout -k 10 "$LIMIT" $CMD act "$(basename "$prog")" \
        --bi-unroll 1 -l disabled 2>&1)
  fi
  rc=$?
  if [ "$rc" -eq 124 ] || [ "$rc" -eq 137 ]; then
    echo "FAIL $prog (no result within ${LIMIT} s)"
    status=1
    return
  fi
  if [ "$mode" = verify ]; then
    got=$(sed -n 's/^Verifying one spec of procedure \([^.]*\)\.\.\. *\([sfv ]*\).*$/\1 \2/p' <<<"$out" |
      awk -v P="$prog" '{ p = $1; $1 = ""; gsub(/ /, ""); print P, "verify", p, $0 }' | sort)
    want=$(awk -v P="$prog" '$1 == P && $2 == "verify" { print $1, $2, $3, $4 }' \
      "$EXPECTED" | sort)
    # gillian-c3 exits 1 where a specification fails, and 0 where all hold
    if grep -q f <<<"$(awk '{ print $4 }' <<<"$want")"; then
      [ "$rc" -eq 1 ] || got="$got
exit $rc"
    else
      [ "$rc" -eq 0 ] || got="$got
exit $rc"
    fi
  else
    got=$({
      awk '/^Proc, GIL Commands/ { p = 1; next } /^Ok 3/ { p = 0 } p' <<<"$out" |
        awk -F', ' -v P="$prog" '{ print P, "act", $1, $3, $4, $5 }'
      awk -F', ' -v P="$prog" '/^STACK: / { print P, "act", $1 }' <<<"$out"
    } | sort)
    want=$(awk -v P="$prog" '$1 == P && $2 == "act"' "$EXPECTED" | sort)
    [ "$rc" -eq 0 ] || got="$got
exit $rc"
  fi
  if [ "$got" != "$want" ]; then
    echo "FAIL $prog (differs from $(basename "$EXPECTED"))"
    diff <(echo "$want") <(echo "$got") | sed 's/^/     /'
    status=1
    return
  fi
  local known
  known=$(awk -v P="$prog" '$1 == P && $6 == "known" { printf " %s", $3 }' "$EXPECTED")
  if [ -n "$known" ]; then
    echo "ok   $prog (known failure, which the Rocq proves:$known)"
  else
    echo "ok   $prog"
  fi
}

for prog in $(awk '!/^#/ && NF { print $1 }' "$EXPECTED" | uniq); do
  mode=$(awk -v P="$prog" '$1 == P { print $2; exit }' "$EXPECTED")
  run "$prog" "$mode"
done

exit $status
