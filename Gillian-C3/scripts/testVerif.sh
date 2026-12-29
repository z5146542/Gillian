#!/usr/bin/env bash
# Verifies Gillian-C3's verification examples: the seven programs of Gillian-C's
# scripts/testVerif.sh and the pair of its testMultifile.sh, as edited for this
# instance (examples/verification/README.md), and the checks beside them.
#
# A run fails if gillian-c3 exits non-zero, or if it obtains no symbolic test:
# a specification whose precondition is false passes vacuously, with "Obtained 0
# symbolic tests". The run of a false specification (refused below) must end
# with its postcondition not satisfied, or with a loop that breaks its invariant.
# A run that stops elsewhere (stopped below) must end with the message it names, and so must
# one whose annotation the front end refuses (malformed below).
#
# usage: Gillian-C3/scripts/testVerif.sh
#        GILLIAN_C3=<command> overrides "dune exec -- gillian-c3".
set -u

HERE=$(cd "$(dirname "$0")/../examples/verification" && pwd)
CMD=${GILLIAN_C3:-dune exec -- gillian-c3}
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
cp -r "$HERE"/. "$WORK"

status=0
run() {
  local label=$1 dir=$2
  shift 2
  local out rc
  out=$(cd "$WORK/$dir" && $CMD verify "$@" -l disabled 2>&1)
  rc=$?
  if [ "$rc" -ne 0 ]; then
    echo "FAIL $label (exit $rc)"
    status=1
  elif grep -q "Obtained 0 symbolic tests" <<<"$out"; then
    echo "FAIL $label (no symbolic test)"
    status=1
  else
    echo "ok   $label"
  fi
}

# A false specification, the only one of its file: verify must refuse it at its
# postcondition, or at the invariant of its loop.
refused() {
  local label=$1 dir=$2
  shift 2
  local out rc
  out=$(cd "$WORK/$dir" && $CMD verify "$@" -l disabled 2>&1)
  rc=$?
  if [ "$rc" -ne 1 ]; then
    echo "FAIL $label (exit $rc, expected 1)"
    status=1
  elif ! grep -qE "Couldn't satisfy postcondition|MATCH INVARIANT FAILURE" <<<"$out"; then
    echo "FAIL $label (not refused at its postcondition or invariant)"
    status=1
  else
    echo "ok   $label (refused)"
  fi
}

# A specification that verify stops at, with the message given.
stopped() {
  local label=$1 dir=$2 message=$3
  shift 3
  local out rc
  out=$(cd "$WORK/$dir" && $CMD verify "$@" -l disabled 2>&1)
  rc=$?
  if [ "$rc" -ne 1 ]; then
    echo "FAIL $label (exit $rc, expected 1)"
    status=1
  elif ! grep -qF "$message" <<<"$out"; then
    echo "FAIL $label (not stopped with: $message)"
    status=1
  else
    echo "ok   $label (stopped)"
  fi
}

# A specification that is refused before any is run, with the message given.
malformed() {
  local label=$1 dir=$2 message=$3
  shift 3
  local out
  if out=$(cd "$WORK/$dir" && $CMD verify "$@" -l disabled 2>&1); then
    echo "FAIL $label (exit 0)"
    status=1
  elif ! grep -qF "$message" <<<"$out"; then
    echo "FAIL $label (not refused with: $message)"
    status=1
  else
    echo "ok   $label (refused by the front end)"
  fi
}

for p in sll dll priQ sort vector array batch; do
  run "$p" . "$p.c"
done
run "sll_a + sll_b" . sll_a.c sll_b.c
for c in char_field_range global_points_to float_points_to array_window \
  one_past_end empty_window_ptr null_test null_test_malloced byte_is_a_byte \
  first_byte store_300_is_44 global_address branch_outs address_moved_twice \
  loop_rounds zeros_any_size invariant copy_undefined \
  loop_copy fragments_load fragments_and_pointer fragments_half \
  fragments_overwritten nested_loops facts_word \
  cut_array cut_element cut_pointer cut_float bytes_back lent_as_bytes \
  zeros_back undefs_lent \
  part_join part_away part_lent part_integer part_float part_invariant; do
  run "checks/$c" checks "$c.c"
done
for c in address_moved_twice_false loop_rounds_false zeros_one_more_false \
  zeros_last_byte_false zeros_null_false invariant_forgets_false \
  invariant_pointer_false invariant_broken_false \
  copy_one_less_false loop_copy_false fragments_call_false \
  fragments_half_false fragments_swapped_false fragments_overwritten_false \
  cut_array_false cut_element_false cut_pointer_false cut_float_false \
  bytes_back_false lent_as_bytes_false \
  zeros_back_false zeros_tested_false undefs_lent_false undefs_float_false \
  part_join_false part_away_false part_lent_false part_integer_false \
  part_float_false part_invariant_false; do
  refused "checks/$c" checks "$c.c"
done
for c in fragments_mixed fragments_variable fragments_predicate; do
  stopped "checks/$c" checks \
    "an array of integers is given a pointer, or a fragment of one" "$c.c"
done
for c in fragments_unknown_list fragments_unknown_list_false; do
  stopped "checks/$c" checks \
    "an array of integers is asked of memory that holds a pointer" "$c.c"
done
stopped "checks/fragments_wrong_byte_false" checks "Couldn't assert" \
  fragments_wrong_byte_false.c
for c in rebound_false rebound_frame_false; do
  stopped "checks/$c" checks "already has a value outside the loop" "$c.c"
done
stopped "checks/cut_float_zero_false" checks "Couldn't reduce l-nth(undefined" \
  cut_float_zero_false.c
stopped "checks/part_other_bytes_false" checks \
  "are asked of memory that is not known to hold them" part_other_bytes_false.c
malformed "checks/part_bounds" checks "a part is one or more of them" part_bounds.c
malformed "checks/part_other_type" checks "the value is not one of the type named" \
  part_other_type.c
malformed "checks/part_out_of_range" checks \
  "the value is not in the range of the type named" part_out_of_range.c
run "checks/big_endian (--big-endian)" checks big_endian.c --big-endian

exit $status
