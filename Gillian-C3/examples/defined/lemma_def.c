/* The pair in a lemma's conclusion, applied by hand, then two loads. The Rocq
   proves f. */
/*@ pred nounfold dbuf(p, n; c) { ARRAY(p, char, n, c) * ints_in(c, 0, 255) }
    lemma dbuf_open(p, n, c) {
      hypothesis: dbuf(#p, #n, #c)
      conclusions: ARRAY(#p, char, #n, #c) * ints_in(#c, 0, 255)
    }
*/
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * dbuf(#a, #n, #c) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable) * (ret == int(#r))
} */
int f(unsigned char *a, long n) {
  __builtin_annot("apply dbuf_open(#a, #n, #c)");
  return a[0] + a[1];
}
