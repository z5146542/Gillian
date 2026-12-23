/* The fact beside the predicate that holds the ARRAY in the precondition, where it
   does not pair; the postcondition gives the array back paired. The Rocq proves
   f. */
/*@ pred nounfold pbuf(p, n; c) { ARRAY(p, char, n, c) } */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * pbuf(#a, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
} */
void f(unsigned char *a, long n) { __builtin_annot("unfold pbuf(#a, #n, #c)"); }
