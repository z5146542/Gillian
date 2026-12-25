/* One value in two types: int(#n) and long(#n) are the same number, whichever type holds it. */

/*@ spec widen(x) {
  requires: (x == int(#n))
  ensures: (ret == long(#n))
} */
long widen(int x) { return x; }

/*@ spec narrow(x) {
  requires: (x == long(#n)) * (-2147483648 <=# #n) * (#n <=# 2147483647)
  ensures: (ret == int(#n))
} */
int narrow(long x) { return (int)x; }

/*@ spec same(x, y) {
  requires: (x == int(#n)) * (y == long(#n))
  ensures: (ret == int(1))
} */
int same(int x, long y) { return x == y; }
