/* The fact beside the predicate that holds the ARRAY, where it does not pair; the
   predicate unfolded by hand, then two loads. The Rocq proves f. */
/*@ pred nounfold pbuf(p, n; c) { ARRAY(p, char, n, c) } */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * pbuf(#a, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  pbuf(#a, #n, #c) * PERM(#a, Readable) * (ret == int(#r))
} */
int f(unsigned char *a, long n) {
  __builtin_annot("unfold pbuf(#a, #n, #c)");
  return a[0] + a[1];
}
