/* The pair inside a nounfold predicate, unfolded by hand, then two loads. The Rocq
   proves f. */
/*@ pred nounfold dbuf(p, n; c) { ARRAY(p, char, n, c) * ints_in(c, 0, 255) } */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * dbuf(#a, #n, #c) * PERM(#a, Readable)
  ensures:  dbuf(#a, #n, #c) * PERM(#a, Readable) * (ret == int(#r))
} */
int f(unsigned char *a, long n) {
  __builtin_annot("unfold dbuf(#a, #n, #c)");
  return a[0] + a[1];
}
