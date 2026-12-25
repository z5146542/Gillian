#!/usr/bin/env bash
# Compiles again every program that a table "expected" of this directory lists.
# NAME.gil comes from NAME.c. NAME_twin, NAME_twin2 and NAME_wayN, where they have
# no .c of their own, come from NAME.c with -DTWIN, -DTWIN2 and -DWAY=N. A .c that
# no program comes from is an error, and so is one that does not compile.
#
# usage: C2GIL=<compiler> Gillian-CHERI/examples/compiled/compile.sh [DIRECTORY..]
#        With directories, theirs instead of the ones here.
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
: "${C2GIL:?the compiler from C to GIL, see README.md}"
status=0

compile() {
  local dir=$1 options=() program name define used=" " errors
  case $dir in
  "$HERE"/earlier_instance) options=(-I ../paper) ;;
  "$HERE"/cheri_c_tests/*)
    options=(-DTEST_CUSTOM_FRAMEWORK -I ../framework -I ../header -I . -W 'no-#warnings') ;;
  esac
  cd "$dir" || exit 1
  while read -r program _; do
    case $program in '' | '#'*) continue ;; esac
    name=$program define=()
    if [ ! -f "$name.c" ]; then
      case $program in
      *_twin) name=${program%_twin} define=(-DTWIN) ;;
      *_twin2) name=${program%_twin2} define=(-DTWIN2) ;;
      *_way[0-9]) name=${program%_way?} define=(-DWAY="${program##*_way}") ;;
      esac
    fi
    used+="$name "
    if ! errors=$("$C2GIL" "$name.c" "${options[@]}" "${define[@]}" -o "$program.gil" 2>&1); then
      echo "$dir/$program: not compiled"
      echo "$errors"
      status=1
    fi
  done <expected
  for name in *.c; do
    name=${name%.c}
    [[ $used == *" $name "* ]] || { echo "$dir/$name.c: in no row of the table"; status=1; }
  done
}

if [ $# = 0 ]; then
  while read -r table; do compile "$(dirname "$table")"; done < <(find "$HERE" -name expected | sort)
else
  for dir in "$@"; do compile "$(cd "$dir" && pwd)"; done
fi
exit $status
