/* The arrays of merge_u_def.c given back as one plain ARRAY. The Rocq proves f. */
/*@ spec f(p, l, m) {
  requires: (p == #p) * (l == long(#l)) * (m == long(#m)) * (0 <# #l) * (0 <# #m) *
            ARRAY(#p, char, #l, #c) * ints_in(#c, 0, 255) * ARRAY(#p p+ #l, char, #m, #e) * PERM(#p, Readable)
  ensures:  ARRAY(#p, char, #l + #m, #c @ #e) * PERM(#p, Readable)
} */
void f(unsigned char *p, long l, long m) { }
