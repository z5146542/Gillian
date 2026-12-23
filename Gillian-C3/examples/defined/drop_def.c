/* The fact paired in the precondition; the postcondition states it beside the
   predicate that holds the ARRAY, where it does not pair. The Rocq proves f. */
/*@ pred nounfold pbuf(p, n; c) { ARRAY(p, char, n, c) } */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  pbuf(#a, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
} */
void f(unsigned char *a, long n) { __builtin_annot("fold pbuf(#a, #n, #c)"); }
