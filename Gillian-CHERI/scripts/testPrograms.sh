#!/usr/bin/env bash
# Runs the suites of examples/, one directory each: the instance's own checks, which
# "OWN" lists below, and the other programs. The table "expected" of a directory gives each
# program's ending: "ok", or the name of the one error that it stops with. A
# program with no symbolic input runs under exec and under wpst ("both"), and must
# end alike; one with an input under wpst.
#
# A program is a C file, NAME.c. NAME_twin, NAME_twin2 and NAME_wayN, where they
# have no file of their own, are NAME.c with -DTWIN, -DTWIN2 and -DWAY=N. A line
# "options:" of the table gives the compiler's options for its directory: -I, with a
# path from there, -D and -W. A C file that no program comes from is an error, and so
# is one that does not compile. Before the runs of a directory, the calls that the
# compiler printed are compared with the procedures of runtime/.
#
# Specifications are the annotations of a C file, or in GIL, NAME.gil. The file runs
# under verify, and its ending counts only if the run says that it checked each: one
# whose precondition holds nowhere is not checked, nor is any in a file marked
# #internal, and the engine still answers that all succeeded. An ending but "ok" is
# the one of every specification in the file, or of those named after "in". One that
# the memory refuses stops the run before any is checked, so it stands in a file of its
# own. So does an annotation that the front end refuses, whose ending is "refused:" and
# the reason. "trusting" follows where the run says that it takes something on trust, with
# the name of each such thing and why nothing was checked.
#
# A run whose log has the engine's warning that a path was dropped at the
# branching limit does not count, whatever it answers. Only a program with an
# input can drop one, and only its run writes a log: the engine logs the state at
# every command, which is gigabytes for a loop over a block. So a table that has
# a program with an input under "both" is refused.
#
# usage: Gillian-CHERI/scripts/testPrograms.sh [DIRECTORY...]
#        A directory with a table is run in place of those of examples/. Nothing is
#        written to it.
#        C2GIL=<command> names the compiler, for the script and for the instance; the
#        default is c2gil, on the PATH.
#        GILLIAN_CHERI=<command> overrides "dune exec -- gillian-cheri"; it is
#        run in a directory of its own, where the engine writes its log.
set -u

HERE=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(cd "$HERE/.." && pwd)
CMD=${GILLIAN_CHERI:-dune exec --root $ROOT -- gillian-cheri}
export C2GIL=${C2GIL:-c2gil}
command -v "$C2GIL" >/dev/null || { echo "no compiler from C to GIL: $C2GIL"; exit 1; }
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
  if grep -q '^Refused annotation' <<<"$1"; then
    sed -nE 's/^Refused annotation in [^:]*: /refused: /p' <<<"$1"
    return
  fi
  {
    sed -nE "s/.*Errors: ($NAMES)\$/\1/p" <<<"$1"
    sed -nE "s/^[0-9]+\. ($NAMES) \[.*/\1/p" <<<"$1"
    sed -nE "s/.*Errors: [a-z_]+: error \[\"($NAMES)\"\]\$/\1/p" <<<"$1"
    sed -nE 's/.*EFailReached\(([a-z_]+),.*/\1/p' <<<"$1"
    tr -s ' \n' ' ' <<<"$1" |
      grep -oE '(CheriMove\.Refused|"move: store";[^]]*) "PermitStore(Local)?CapViolation"' |
      sed -E 's/.*"(.*)"$/\1/'
    # exec has no word for a freed block beside the window that is moved, or set to zero.
    # It answers the same where the source of a move is below the level that a load needs,
    # or ends past its block: the name is wrong for these two, in which no program here ends.
    tr -s ' \n' ' ' <<<"$1" |
      grep -qE 'use after free|Use_after_free|Window_freed|error \["move: load"(; [^];]*){3}\]' &&
      echo use_after_free
    grep -qE 'free err: perm|Free_too_low|Perm_too_low' <<<"$1" && echo level
    grep -q "in the program's form" <<<"$1" && echo program_form
    grep -q 'the init data names none' <<<"$1" && echo unnamed_global
    grep -v 'the init data names none' <<<"$1" |
      grep -qE 'not covered|Not_covered' && echo not_covered
    grep -q 'asked of memory that is not known to hold them' <<<"$1" && echo other_bytes
    grep -q "Couldn't satisfy postcondition" <<<"$1" && echo postcondition
    if grep -q 'MATCH INVARIANT FAILURE' <<<"$1"; then
      echo invariant
    elif grep -q 'Pure assertion failed' <<<"$1"; then
      echo assert
    fi
    grep -qE "^[0-9]+\. Couldn't assert" <<<"$1" && echo precondition
    grep -q 'Postcondition of .* seems invalid' <<<"$1" && echo impossible_postcondition
  } | sort -u | paste -sd ' ' -
}

# The functions and lemmas in the output $1 of "verify" that have a specification with
# the outcome $2, which stands after what the engine says of it: Success, Failure, or
# Vanished, where no path reaches the end.
outcome() {
  awk -v outcome="$2" '
    /^Verifying .*\.\.\./ { name = $0; sub(/\.\.\..*/, "", name); sub(/.* /, "", name) }
    name != "" && $NF ~ "^" outcome "$" { print name; name = "" }
  ' <<<"$1" | sort -u | paste -sd ' ' -
}

# What a run of "verify" on the file $1, with the output $2, left unchecked: a
# specification whose precondition holds nowhere has no line there, and the engine counts
# one of which every case vanished as proved.
unchecked() {
  local checked left vanished
  checked=$(sed -nE 's/^Verifying .*(procedure|lemma) (.*)\.\.\. .*/\2/p' <<<"$2" | sort -u)
  left=$(sed -nE 's/^(\/\*@ *)?spec ([A-Za-z0-9_]+).*/\2/p' "$1" | sort -u |
    comm -23 - <(echo "$checked") | paste -sd ' ' -)
  if [ -z "$checked" ]; then
    printf %s ", with nothing checked"
  elif [ -n "$left" ]; then
    printf %s ", with $left not checked"
  fi
  vanished=$(comm -23 <(outcome "$2" Vanished | tr ' ' '\n') \
    <(outcome "$2" '(Success|Failure)' | tr ' ' '\n') | paste -sd ' ' -)
  [ -n "$vanished" ] && printf %s ", with $vanished vanished"
}

# What a run with the output $1 takes on trust: each name, and the reason up to a colon.
trusted() {
  sed -nE 's/^The (specification of|lemma|facts of the predicate) ([^ ,]+)(,.*,)? (is|are) taken on trust\. ([^:]*[^:.]).*/\2 (\5)/p' \
    <<<"$1" | paste -sd ' ' -
}

# Runs the program $1 of the directory $2 under the mode $3 and compares its ending
# with $4. The level of the log is $5, and what follows is the file and its options.
run() {
  local program=$1 name=${2#"$EX"/}/$1 mode=$3 expected=$4 log=$5 out code got debug=()
  shift 5
  [ "$mode" = exec ] && debug=(--debug)
  rm -f "$WORK/file.log"
  out=$(cd "$WORK" && $CMD "$mode" "${debug[@]}" -l "$log" "$@" 2>&1)
  code=$?
  got=$(errors "$out")
  if [ "$code" = 0 ] && [ -z "$got" ]; then got=ok; fi
  [ "$code" != 0 ] && [ -z "$got" ] && got="exit $code"
  if [ "$mode" = verify ] && { [ "$code" = 0 ] || grep -q '^Verifying ' <<<"$out"; }; then
    got="$got$(unchecked "${!#}" "$out")"
    if [ "$code" != 0 ] && [ -n "$(outcome "$out" Success)" ]; then
      got="$got in $(outcome "$out" Failure)"
    fi
    if grep -q 'taken on trust' <<<"$out"; then
      got="$got, trusting $(trusted "$out")"
    fi
  fi
  if grep -qs 'MAX BRANCHING STOP' "$WORK/file.log"; then got="$got, with a path dropped"; fi
  runs=$((runs + 1))
  if [ "$got" = "$expected" ]; then
    printf '%-44s %-6s %s\n' "$name" "$mode" "$got"
  else
    printf '%-44s %-6s %s   EXPECTED %s\n' "$name" "$mode" "$got" "$expected"
    status=1
  fi
}

# Sets "source" to the C file of the program $2 of the directory $1, and "macro" to
# what it is compiled with.
source_of() {
  source=$1/$2.c macro=()
  [ -f "$source" ] && return
  case $2 in
  *_twin) source=$1/${2%_twin}.c macro=(-DTWIN) ;;
  *_twin2) source=$1/${2%_twin2}.c macro=(-DTWIN2) ;;
  *_way[0-9]) source=$1/${2%_way?}.c macro=(-DWAY="${2##*_way}") ;;
  esac
}

# Runs the programs that the table of the directory $1 lists, and refuses a file of
# the directory that it does not list.
suite() {
  local program mode expected file source macro text given all fine code
  local used=" " before=$runs
  local gil=$WORK/gil options=() word last=
  if [ ! -f "$1/expected" ]; then
    echo "${1#"$EX"/}: no table"
    status=1
    return
  fi
  for word in $(sed -n 's/^options://p' "$1/expected"); do
    [ "$last" = -I ] && word=$1/$word
    options+=("$word") last=$word
  done

  rm -rf "$gil"
  mkdir "$gil"
  echo __builtin_annot >"$gil/declared"
  while read -r program mode expected; do
    case $program in '' | '#'* | options:) continue ;; esac
    if [ -f "$1/$program.gil" ]; then
      used+="$program.gil "
      continue
    fi
    source_of "$1" "$program"
    used+="$(basename "$source") "
    # under verify the instance has every function translated, and 2 says that some are
    # refused
    all=() fine=0
    [ "$mode" = verify ] && all=(--all-functions --facts "$WORK/facts") fine=2
    "$C2GIL" "$source" "${options[@]}" "${macro[@]}" "${all[@]}" \
      >"$gil/$program.gil" 2>"$WORK/errors"
    code=$?
    [ "$mode" = verify ] &&
      sed -nE 's/.*"procedure":"([^"]*)".*"declared":true.*/\1/p' "$WORK/facts" >>"$gil/declared"
    if [ $code != 0 ] && [ $code != $fine ]; then
      echo "${1#"$EX"/}/$program: not compiled"
      cat "$WORK/errors"
      rm "$gil/$program.gil"
      status=1
    fi
  done <"$1/expected"
  for file in "$1"/*.c "$1"/*.gil; do
    [[ ! -f $file || $used == *" $(basename "$file") "* ]] ||
      { echo "${file#"$EX"/}: not in the table"; status=1; }
  done
  calls "$gil"

  while read -r program mode expected; do
    case $program in '' | '#'* | options:) continue ;; esac
    if [ -f "$1/$program.gil" ]; then
      text=$1/$program.gil given=(-a "$1/$program.gil")
    else
      text=$gil/$program.gil
      [ -f "$text" ] || continue
      source_of "$1" "$program"
      given=("${options[@]}" "${macro[@]}" "$source")
    fi
    case $mode in
    both)
      if grep -q fresh_svar "$text"; then
        echo "${1#"$EX"/}/expected: $program has an input, and is for wpst alone"
        status=1
        continue
      fi
      run "$program" "$1" exec "$expected" disabled "${given[@]}"
      run "$program" "$1" wpst "$expected" disabled "${given[@]}"
      ;;
    wpst | verify) run "$program" "$1" "$mode" "$expected" normal "${given[@]}" ;;
    *) echo "${1#"$EX"/}/expected: no mode $mode"; status=1 ;;
    esac
  done <"$1/expected"
  echo "${1#"$EX"/}: $((runs - before)) runs"
}

# Compares each call in the files of the directory $1 with the procedures of the
# runtime and of the file itself, by name and by number of arguments. The engine
# says nothing of a call that does not fit: a missing argument is undefined, one
# too many is dropped, and a procedure that does not exist stops a path only where
# it is called. A compiler prints a call on one line; one that goes on is refused.
# "$1/declared" lists what has no procedure and is looked at by the front end: a
# function that is only declared, and an annotation in a body, which is printed as a
# call.
calls() {
  compgen -G "$1/*.gil" >/dev/null || return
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
    pass == 0 { declared[$0]; next }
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
        else if (name in declared) continue
        else { print FILENAME ":" FNR ": no procedure " name; bad = 1; continue }
        if (n != want) {
          print FILENAME ":" FNR ": " name " takes " want ", and is called with " n
          bad = 1
        }
      }
    }
    END { exit bad }
  ' "$1/declared" pass=1 "$HERE"/runtime/*.gil own=1 "$1"/*.gil pass=2 "$1"/*.gil || status=1
}

if [ $# -gt 0 ]; then
  for directory in "$@"; do
    directory=$(cd "$directory" && pwd) || { status=1; continue; }
    suite "$directory"
  done
  echo "$runs runs"
  exit $status
fi

OWN='permissions runtime specifications annotated annotated_refused on_trust'
for directory in $OWN; do
  suite "$EX/$directory"
done
checks=$runs

for directory in paper paper_twins inputs earlier_instance \
  cheri_c_tests/as_written cheri_c_tests/adapted \
  undefined_stored undefined_copied; do
  suite "$EX/$directory"
done

echo "$checks runs of the instance's checks, $((runs - checks)) of the other programs"
exit $status
