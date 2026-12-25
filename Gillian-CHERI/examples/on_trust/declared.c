/* A function that this file only declares, by a specification that is taken as it is. */
int next(int x);

/*@ axiomatic spec next(n) {
  requires: (n == int(#n)) * (#n <# 100)
  ensures: (ret == int(#m)) * (#m == (#n + 1))
} */

/*@ spec twice(x) {
  requires: (x == int(#n)) * (#n <# 98)
  ensures: (ret == int(#m)) * (#m == (#n + 2))
} */
int twice(int x)
{
#ifdef TWIN
  return next(x);
#else
  return next(next(x));
#endif
}
