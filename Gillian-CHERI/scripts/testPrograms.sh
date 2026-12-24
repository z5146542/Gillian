#!/usr/bin/env bash
# Runs the suites of examples/, one directory each. The table "expected" of a
# directory gives each program's ending: "ok", or the name of the one error that it
# stops with. A program with no symbolic input runs under exec and under wpst
# ("both"), and must end alike; one with an input under wpst. A file of
# specifications runs under verify, and is "ok" only if the run says that it
# checked one: in a file marked #internal the engine checks none, and still
# answers that all succeeded.
#
# A run whose log has the engine's warning that a path was dropped at the
# branching limit does not count, whatever it answers. Only a program with an
# input can drop one, and only its run writes a log: the engine logs the state at
# every command, which is gigabytes for a loop over a block. So a table that has
# a program with an input under "both" is refused.
#
# usage: Gillian-CHERI/scripts/testPrograms.sh
#        GILLIAN_CHERI=<command> overrides "dune exec -- gillian-cheri"; it is
#        run in a directory of its own, where the engine writes its log.
set -u

HERE=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(cd "$HERE/.." && pwd)
CMD=${GILLIAN_CHERI:-dune exec --root $ROOT -- gillian-cheri}
EX="$HERE/examples"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

status=0
runs=0

# The checks' errors are one name; the memory's own has more around it, over
# several lines for a refused move. A failure of the runtime is named by its
# procedure's "fail".
NAMES='TagViolation|PermitLoadViolation|PermitStoreViolation|PermitStoreCapViolation|PermitStoreLocalCapViolation|LengthViolation|BadAddressViolation|logical|after|Type'

# The errors in a run's output, by name, each once.
errors() {
  {
    sed -nE "s/.*Errors: ($NAMES)\$/\1/p" <<<"$1"
    sed -nE "s/.*Errors: [a-z]+: error \[\"($NAMES)\"\]\$/\1/p" <<<"$1"
    sed -nE 's/.*EFailReached\(([a-z_]+),.*/\1/p' <<<"$1"
    tr -s ' \n' ' ' <<<"$1" |
      grep -oE '(CheriMove\.Refused|"move: store";[^]]*) "PermitStore(Local)?CapViolation"' |
      sed -E 's/.*"(.*)"$/\1/'
    grep -qE 'use after free|Use_after_free' <<<"$1" && echo use_after_free
    grep -qE 'free err: perm|Free_too_low' <<<"$1" && echo level
    grep -q 'the init data names none' <<<"$1" && echo unnamed_global
    grep -v 'the init data names none' <<<"$1" |
      grep -qE 'not covered|Not_covered' && echo not_covered
    grep -q "Couldn't satisfy postcondition" <<<"$1" && echo postcondition
  } | sort -u | paste -sd ' ' -
}

# Runs $1 under the mode $2 and compares its ending with $3. The level of the log
# is $4.
run() {
  local file=$1 mode=$2 expected=$3 log=$4 out code got debug=()
  [ "$mode" = exec ] && debug=(--debug)
  rm -f "$WORK/file.log"
  out=$(cd "$WORK" && $CMD "$mode" "${debug[@]}" -l "$log" -a "$file" 2>&1)
  code=$?
  got=$(errors "$out")
  if [ "$code" = 0 ] && [ -z "$got" ]; then got=ok; fi
  [ "$code" != 0 ] && [ -z "$got" ] && got="exit $code"
  if [ "$mode $got" = "verify ok" ] && ! grep -q '^Verifying ' <<<"$out"; then
    got="$got, with nothing checked"
  fi
  if grep -qs 'MAX BRANCHING STOP' "$WORK/file.log"; then got="$got, with a path dropped"; fi
  runs=$((runs + 1))
  if [ "$got" = "$expected" ]; then
    printf '%-44s %-5s %s\n' "${file#"$EX"/}" "$mode" "$got"
  else
    printf '%-44s %-5s %s   EXPECTED %s\n' "${file#"$EX"/}" "$mode" "$got" "$expected"
    status=1
  fi
}

# Runs the programs that the table examples/$1/expected lists, and refuses a
# program of the directory that it does not list.
suite() {
  local program mode expected
  while read -r program mode expected; do
    case $program in '' | '#'*) continue ;; esac
    case $mode in
    both)
      if grep -q fresh_svar "$EX/$1/$program.gil"; then
        echo "$1/expected: $program has an input, and is for wpst alone"
        status=1
        continue
      fi
      run "$EX/$1/$program.gil" exec "$expected" disabled
      run "$EX/$1/$program.gil" wpst "$expected" disabled
      ;;
    wpst | verify) run "$EX/$1/$program.gil" "$mode" "$expected" normal ;;
    *) echo "$1/expected: no mode $mode"; status=1 ;;
    esac
  done <"$EX/$1/expected"
  for program in "$EX/$1"/*.gil; do
    program=$(basename "$program" .gil)
    awk -v p="$program" '$1 == p { found = 1 } END { exit !found }' "$EX/$1/expected" ||
      { echo "$1/$program: not in the table"; status=1; }
  done
}

suite permissions
suite runtime
suite symbolic
suite specifications
suite paper

echo "$runs runs"
exit $status
