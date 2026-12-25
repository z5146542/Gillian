/* What a predicate states after its definitions is known wherever it holds, also while it is
   folded. So what folds it has to prove that, and in an ensures too. */

/*@ pred nounfold digit(x; d) {
  (x == int(d))
} facts: (0 <=# d) && (d <=# 9)

spec clamp(n) {
  requires: (n == int(#n)) * (0 <=# #n)
  ensures: digit(ret, #d)
} */
int clamp(int n)
{
#ifndef TWIN
  if (n > 9)
    return 9;
#endif
  return n;
}

/*@ spec next(n) {
  requires: digit(n, #d)
  ensures: (ret == int(#r)) * (#r <=# 10)
} */
int next(int n)
{
  __builtin_annot("unfold digit(n, #d)");
  return n + 1;
}
