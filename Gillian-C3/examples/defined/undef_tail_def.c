/* A defined array beside undefined bytes; a store into the undefined part; the
   defined part given back defined, the rest as a plain ARRAY. The Rocq proves f. */
/*@ spec f(p, l, n) {
  requires: (p == #p) * (l == long(#l)) * (n == long(#n)) * (0 <# #l) * ((#l + 1) <# #n) *
            ARRAY(#p, char, #l, #c) * ints_in(#c, 0, 255) * UNDEFS(#p p+ #l, #n - #l) * PERM(#p, Writable)
  ensures:  ARRAY(#p, char, #l, #c) * ints_in(#c, 0, 255) * ARRAY(#p p+ #l, char, #n - #l, #t) * PERM(#p, Writable)
} */
void f(unsigned char *p, long l, long n) { p[l] = 7; }
