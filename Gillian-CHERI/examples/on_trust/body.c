/* An axiomatic specification of a function that has a body: the body is not looked at. Here
   the specification is false, and what a caller claims by it is proved. */

/*@ axiomatic spec next(n) {
  requires: (n == int(#n)) * (#n <# 100)
  ensures: (ret == int(#m)) * (#m == (#n + 1))
} */
int next(int n)
{
  return n;
}

/*@ spec twice(x) {
  requires: (x == int(#n)) * (#n <# 98)
  ensures: (ret == int(#m)) * (#m == (#n + 2))
} */
int twice(int x)
{
  return next(next(x));
}
