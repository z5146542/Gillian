/* Three loads from a defined array of symbolic count, none of which reads an
   undefined element. The Rocq proves f. */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (3 <# #n) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable) * (ret == int(#r))
} */
int f(unsigned char *a, long n) { return a[0] + a[1] + a[2]; }
