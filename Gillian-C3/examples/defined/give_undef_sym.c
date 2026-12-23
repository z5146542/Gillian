/* As give_undef_lit.c, at a symbolic count. The Rocq refutes f. */
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
} */
void f(unsigned char *a, long n) { }
