/* A fact at a narrower range than the chunk's, which does not pair; two loads.
   The Rocq proves f. */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 9) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) * (ret == int(#r))
} */
int f(unsigned char *a, long n) { return a[0] + a[1]; }
