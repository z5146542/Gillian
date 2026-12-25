#!/usr/bin/env bash
# Runs the suites of examples/, one directory each: the instance's own checks, and
# the programs that a compiler printed, in compiled/. The table "expected" of a
# directory gives each program's ending: "ok", or the name of the one error that it
# stops with. A program with no symbolic input runs under exec and under wpst
# ("both"), and must end alike; one with an input under wpst. A file of
# specifications runs under verify, and its ending counts only if the run says that
# it checked each: one whose precondition holds nowhere is not checked, nor is any
# in a file marked #internal, and the engine still answers that all succeeded. An
# ending but "ok" is the one of every specification in the file. One that the memory
# refuses stops the run before any is checked, so it stands in a file of its own.
#
# A run whose log has the engine's warning that a path was dropped at the
# branching limit does not count, whatever it answers. Only a program with an
# input can drop one, and only its run writes a log: the engine logs the state at
# every command, which is gigabytes for a loop over a block. So a table that has
# a program with an input under "both" is refused.
#
# A compiled file is a snapshot, and its calls are compared with the procedures of
# runtime/ before it runs.
#
# usage: Gillian-CHERI/scripts/testPrograms.sh [DIRECTORY...]
#        A directory with a table is run as a suite of compiled programs, in
#        place of those of examples/.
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
    sed -nE "s/.*Errors: [a-z_]+: error \[\"($NAMES)\"\]\$/\1/p" <<<"$1"
    sed -nE 's/.*EFailReached\(([a-z_]+),.*/\1/p' <<<"$1"
    tr -s ' \n' ' ' <<<"$1" |
      grep -oE '(CheriMove\.Refused|"move: store";[^]]*) "PermitStore(Local)?CapViolation"' |
      sed -E 's/.*"(.*)"$/\1/'
    grep -qE 'use after free|Use_after_free' <<<"$1" && echo use_after_free
    grep -qE 'free err: perm|Free_too_low|Perm_too_low' <<<"$1" && echo level
    grep -q "in the program's form" <<<"$1" && echo program_form
    grep -q 'the init data names none' <<<"$1" && echo unnamed_global
    grep -v 'the init data names none' <<<"$1" |
      grep -qE 'not covered|Not_covered' && echo not_covered
    grep -q "Couldn't satisfy postcondition" <<<"$1" && echo postcondition
    grep -q 'Pure assertion failed' <<<"$1" && echo assert
  } | sort -u | paste -sd ' ' -
}

# What a run of "verify" on the file $1, with the output $2, left unchecked: a
# specification whose precondition holds nowhere has no line there.
unchecked() {
  local checked left
  checked=$(sed -nE 's/^Verifying .* procedure (.*)\.\.\. .*/\1/p' <<<"$2" | sort -u)
  left=$(sed -nE 's/^spec ([A-Za-z0-9_]+).*/\1/p' "$1" | sort -u |
    comm -23 - <(echo "$checked") | paste -sd ' ' -)
  if [ -z "$checked" ]; then
    echo ", with nothing checked"
  elif [ -n "$left" ]; then
    echo ", with $left not checked"
  fi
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
  if [ "$mode" = verify ] && { [ "$code" = 0 ] || grep -q '^Verifying ' <<<"$out"; }; then
    got="$got$(unchecked "$file" "$out")"
    if [ "$code" != 0 ] && grep -q '^Verifying .* Success' <<<"$out"; then
      got="$got, and some hold"
    fi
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

# Runs the programs that the table of the directory $1 lists, and refuses a
# program of the directory that it does not list.
suite() {
  local program mode expected before=$runs
  if [ ! -f "$1/expected" ]; then
    echo "${1#"$EX"/}: no table"
    status=1
    return
  fi
  while read -r program mode expected; do
    case $program in '' | '#'*) continue ;; esac
    case $mode in
    both)
      if grep -q fresh_svar "$1/$program.gil"; then
        echo "${1#"$EX"/}/expected: $program has an input, and is for wpst alone"
        status=1
        continue
      fi
      run "$1/$program.gil" exec "$expected" disabled
      run "$1/$program.gil" wpst "$expected" disabled
      ;;
    wpst | verify) run "$1/$program.gil" "$mode" "$expected" normal ;;
    *) echo "${1#"$EX"/}/expected: no mode $mode"; status=1 ;;
    esac
  done <"$1/expected"
  for program in "$1"/*.gil; do
    program=$(basename "$program" .gil)
    awk -v p="$program" '$1 == p { found = 1 } END { exit !found }' "$1/expected" ||
      { echo "${1#"$EX"/}/$program: not in the table"; status=1; }
  done
  echo "${1#"$EX"/}: $((runs - before)) runs"
}

# Compares each call in the files of the directory $1 with the procedures of the
# runtime and of the file itself, by name and by number of arguments. The engine
# says nothing of a call that does not fit: a missing argument is undefined, one
# too many is dropped, and a procedure that does not exist stops a path only where
# it is called. A compiler prints a call on one line; one that goes on is refused.
calls() {
  LC_ALL=C awk '
    # the number of arguments in s, the text after the opening bracket
    function arguments(s,   i, c, n, depth, quoted, some) {
      for (i = 1; i <= length(s); i++) {
        c = substr(s, i, 1)
        if (c == "\"") quoted = !quoted
        else if (quoted) continue
        else if (index("([{", c)) depth++
        else if (index(")]}", c)) { if (!depth--) return some ? n + 1 : 0 }
        else if (c == "," && !depth) n++
        if (c != " ") some = 1
      }
      return "an unknown number of"
    }
    { gsub(/\(\*[^*]*\*\)/, "") }
    pass == 1 && /^ *proc / {
      name = $0; sub(/^ *proc +"?/, "", name); sub(/[^A-Za-z0-9_].*/, "", name)
      rest = $0; sub(/^[^(]*\(/, "", rest)
      has[own ? FILENAME : "", name] = arguments(rest)
    }
    pass == 2 {
      rest = $0
      while (match(rest, /:= *"[A-Za-z0-9_]+"\(/)) {
        name = substr(rest, RSTART, RLENGTH); gsub(/^:= *"|"\($/, "", name)
        rest = substr(rest, RSTART + RLENGTH)
        n = arguments(rest)
        if ((FILENAME, name) in has) want = has[FILENAME, name]
        else if (("", name) in has) want = has["", name]
        else { print FILENAME ":" FNR ": no procedure " name; bad = 1; continue }
        if (n != want) {
          print FILENAME ":" FNR ": " name " takes " want ", and is called with " n
          bad = 1
        }
      }
    }
    END { exit bad }
  ' pass=1 "$HERE"/runtime/*.gil own=1 "$1"/*.gil pass=2 "$1"/*.gil || status=1
}

if [ $# -gt 0 ]; then
  for directory in "$@"; do
    directory=$(cd "$directory" && pwd) || { status=1; continue; }
    calls "$directory"
    suite "$directory"
  done
  echo "$runs runs"
  exit $status
fi

for directory in permissions runtime symbolic specifications; do
  suite "$EX/$directory"
done
checks=$runs

for directory in paper paper_twins inputs earlier_instance \
  cheri_c_tests/as_written cheri_c_tests/adapted \
  undefined_stored undefined_copied; do
  calls "$EX/compiled/$directory"
  suite "$EX/compiled/$directory"
done

echo "$checks runs of the instance's checks, $((runs - checks)) of compiled programs"
exit $status
