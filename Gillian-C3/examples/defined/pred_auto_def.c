/* The pair inside a predicate the engine unfolds on its own, then two loads. The
   Rocq proves f. */
/*@ pred dbuf(p, n; c) { ARRAY(p, char, n, c) * ints_in(c, 0, 255) } */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * dbuf(#a, #n, #c) * PERM(#a, Readable)
  ensures:  dbuf(#a, #n, #c) * PERM(#a, Readable) * (ret == int(#r))
} */
int f(unsigned char *a, long n) { return a[0] + a[1]; }
