/* widths.c without the bounds: a long may not fit an int, and a char may not hold it. */

/*@ spec narrow(x) {
  requires: (x == long(#n))
  ensures: (ret == int(#n))
} */
int narrow(long x) { return (int)x; }

/*@ spec shorten(x) {
  requires: (x == int(#n))
  ensures: (ret == int(#n))
} */
unsigned char shorten(int x) { return x; }
