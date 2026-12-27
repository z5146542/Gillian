#!/usr/bin/env bash
# Runs Gillian-C3's concrete memory (examples/concrete/PORT.md):
#
# 1. the six programs of Gillian-C's examples/concrete through bulk-exec, from
#    Gillian-C's sources, as Gillian-C's scripts/testConcrete.sh runs them:
#    each must return 0;
# 2. the programs of examples/concrete/pass, which check themselves: main
#    returns 0, or the number of the first check that fails. Each must return
#    0 through bulk-exec, through exec (the return value of the final state
#    --debug prints) and through symbolic testing (the return value of main's
#    last state in the log at -l normal);
# 3. the programs of examples/integers with no symbolic input, which check
#    themselves with ASSERT: each must return 0 through exec and through
#    symbolic testing, as in 2;
# 4. the programs of examples/concrete/differs, on which the instance does not
#    give C's answer: each must give the result recorded here, in both modes;
# 5. the programs of examples/concrete, which must fail: each exits as
#    recorded here, and its error names the recorded reason.
#
# usage: Gillian-C3/scripts/testConcrete.sh
#        GILLIAN_C3=<command> overrides "dune exec -- gillian-c3".
set -u

HERE=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(cd "$HERE/.." && pwd)
CMD=${GILLIAN_C3:-dune exec -- gillian-c3}
EX="$HERE/examples/concrete"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

status=0

# The value exec's final state gives main's return, or "none".
exec_ret() {
  local out=$1
  local r
  r=$(grep -o '(ret: [^)]*)' <<<"$out" | tail -n 1 | sed 's/^(ret: //; s/)$//')
  echo "${r:-none}"
}

# The values main returns at its top level in a symbolic run's log, or "none".
sym_ret() {
  awk '
    /^--main: [0-9]+--$/ { blk = "main"; cmd = ""; procs = ""; next }
    /^--.*: [0-9]+--$/ { blk = "other"; next }
    /^CMD: / { cmd = $0 }
    /^PROCS: / { procs = $0 }
    /^  \(ret: / {
      if (blk == "main" && cmd == "CMD: return" && procs == "PROCS: [main]") {
        v = $0; gsub(/Lit /, "", v); sub(/^  \(ret: /, "", v); sub(/\)$/, "", v)
        print v
      }
    }' "$1" | sort -u | paste -sd ' ' -
}

# Runs the program in both modes: sets erc, eret, src, sret.
both() {
  local file=$1 dir out
  dir="$WORK/$(basename "$file" .c)"
  mkdir -p "$dir"
  out=$(cd "$dir" && $CMD exec "$file" -l disabled --debug 2>&1)
  erc=$?
  eret=$(exec_ret "$out")
  (cd "$dir" && $CMD wpst "$file" -l normal >/dev/null 2>&1)
  src=$?
  sret=$(sym_ret "$dir/file.log")
  sret=${sret:-none}
}

# 1. The six programs, each returning 0.
if (cd "$WORK" && $CMD bulk-exec "$ROOT/Gillian-C/examples/concrete" >"$WORK/bulk.log" 2>&1); then
  echo "ok   bulk-exec Gillian-C/examples/concrete"
else
  echo "FAIL bulk-exec Gillian-C/examples/concrete"
  cat "$WORK/bulk.log"
  status=1
fi

# 2. Programs that check themselves: 0 through bulk-exec, exec and wpst.
if (cd "$WORK" && $CMD bulk-exec "$EX/pass" >"$WORK/bulk-pass.log" 2>&1); then
  echo "ok   bulk-exec examples/concrete/pass"
else
  echo "FAIL bulk-exec examples/concrete/pass"
  cat "$WORK/bulk-pass.log"
  status=1
fi
zero='{{ "int", 0i }}'
for file in "$EX"/pass/*.c; do
  both "$file"
  name="pass/$(basename "$file")"
  if [ "$eret" = "$zero" ] && [ "$sret" = "$zero" ]; then
    echo "ok   $name (exec and wpst return 0)"
  else
    echo "FAIL $name (exec: exit $erc, returns $eret; wpst: exit $src, returns $sret)"
    status=1
  fi
done

# 3. Programs that check themselves with ASSERT: 0 through exec and wpst.
for name in global_short literal_high_bit literal_long; do
  both "$HERE/examples/integers/$name.c"
  if [ "$eret" = "$zero" ] && [ "$sret" = "$zero" ]; then
    echo "ok   integers/$name.c (exec and wpst return 0)"
  else
    echo "FAIL integers/$name.c (exec: exit $erc, returns $eret; wpst: exit $src, returns $sret)"
    status=1
  fi
done

# 4. Programs on which the instance does not give C's answer: the result in
#    each mode, as recorded (a return value, or "fails").
differs() {
  local exec_expected=$1 wpst_expected=$2 name=$3 eo so
  both "$EX/differs/$name.c"
  if [ "$erc" -eq 0 ]; then eo=$eret; else eo=fails; fi
  if [ "$src" -eq 0 ]; then so=$sret; else so=fails; fi
  if [ "$eo" = "$exec_expected" ] && [ "$so" = "$wpst_expected" ]; then
    echo "ok   differs/$name.c (exec: $eo; wpst: $so)"
  else
    echo "FAIL differs/$name.c (exec: $eo, expected $exec_expected; wpst: $so, expected $wpst_expected)"
    status=1
  fi
}

differs '{{ "int", 1i }}' '{{ "int", 1i }}' float_single
differs fails fails float_from_int_bytes
differs fails fails float_two_floats

# 5. Programs that must fail: the exit status, and the reason the run prints
#    with --debug.
fails() {
  local rc_expected=$1 reason=$2 name=$3 rc out
  out=$(cd "$WORK" && $CMD exec "$EX/$name.c" -l disabled --debug 2>&1)
  rc=$?
  if [ "$rc" -ne "$rc_expected" ]; then
    echo "FAIL $name (exit $rc, expected $rc_expected)"
    status=1
  elif ! grep -qF -- "$reason" <<<"$out"; then
    echo "FAIL $name (no \"$reason\")"
    status=1
  else
    echo "ok   $name ($reason)"
  fi
}

fails 1 '"outofbounds"' out_of_bounds_by_one
fails 1 '"free sub: use after free"' use_after_free
fails 1 '"free err: double free"' double_free
fails 1 'Deallocating an invalid pointer' free_interior
fails 1 '"free err: perm"' free_dropped_permission
fails 1 '"perm: too low"' store_to_string_literal
fails 1 '"misaligned"' misaligned_access
fails 125 'Expected list, got undefined' undefined_load
fails 1 '"outofbounds"' wrapped_offset
fails 1 '"outofbounds"' wrapped_address_store
no_number='a switch on a value that is no number'
fails 1 "$no_number" switch_on_address
fails 1 "$no_number" switch_on_address_no_default
fails 1 "$no_number" switch_on_undefined

exit $status
