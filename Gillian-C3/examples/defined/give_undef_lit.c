/* An array of three elements not stated defined, given back defined: an element
   may be undefined. The Rocq refutes f. */
/*@ spec f(a) {
  requires: (a == #a) * ARRAY(#a, char, 3, #c) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, 3, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
} */
void f(unsigned char *a) { }
