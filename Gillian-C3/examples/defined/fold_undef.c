/* The predicate of fold_def.c folded from an array not stated defined: an element
   may be undefined. The Rocq refutes f. */
/*@ pred nounfold dbuf(p, n; c) { ARRAY(p, char, n, c) * ints_in(c, 0, 255) } */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
  ensures:  dbuf(#a, #n, #c) * PERM(#a, Readable)
} */
void f(unsigned char *a, long n) { __builtin_annot("fold dbuf(#a, #n, #c)"); }
