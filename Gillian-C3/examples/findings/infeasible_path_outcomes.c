/* P(x) holds of 1 and of 2 only, and is nounfold. Each of the last three functions has
   P(#x) in its precondition and calls is_zero(x), whose first postcondition says #x == 0.
   The path through that postcondition is infeasible, but nothing unfolds P(#x) there: the
   fact comes from producing a postcondition, not from assuming a branch condition, which
   would unfold P(#x) and drop the path.

   vanishes: the infeasible path fails the postcondition at (not (#x == 0)), a failure the
             matcher counts as fixable. Its recovery unfolds P(#x), which has no definition
             with #x == 0, so the match returns no result and the path counts as a success:
             "v".
   matches:  the infeasible path matches the postcondition: "s".
   fails:    the infeasible path fails the postcondition at the return value, which the
             matcher does not count as fixable, so no recovery runs: "f". */

/*@ pred nounfold P(x) { (x == 1); (x == 2) } */

/*@ spec is_zero(x) {
  requires: (x == int(#x))
  ensures:  (#x == 0) * (ret == int(1));
            (not (#x == 0)) * (ret == int(0))
} */
int is_zero(int x) { return x == 0; }

/*@ spec vanishes(x) {
  requires: (x == int(#x)) * P(#x)
  ensures:  (ret == int(0)) * P(#x) * (not (#x == 0))
} */
int vanishes(int x) {
  is_zero(x);
  return 0;
}

/*@ spec matches(x) {
  requires: (x == int(#x)) * P(#x)
  ensures:  (ret == int(0)) * P(#x)
} */
int matches(int x) {
  is_zero(x);
  return 0;
}

/*@ spec fails(x) {
  requires: (x == int(#x)) * P(#x)
  ensures:  (ret == int(0)) * P(#x)
} */
int fails(int x) { return is_zero(x); }
