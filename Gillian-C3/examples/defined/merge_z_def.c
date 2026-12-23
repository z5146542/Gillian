/* A defined array beside zeros, given back as one defined ARRAY. The Rocq proves
   f. */
/*@ spec f(p, l, m) {
  requires: (p == #p) * (l == long(#l)) * (m == long(#m)) * (0 <# #l) * (0 <# #m) *
            ARRAY(#p, char, #l, #c) * ints_in(#c, 0, 255) * ZEROS(#p p+ #l, #m) * PERM(#p, Readable)
  ensures:  ARRAY(#p, char, #l + #m, #d) * ints_in(#d, 0, 255) * PERM(#p, Readable)
} */
void f(unsigned char *p, long l, long m) { }
