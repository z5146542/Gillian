/* A buffer of symbolic size, defined content of symbolic length then undefined
   bytes; a byte stored after the content, and the whole buffer given back as one
   plain ARRAY. The Rocq proves f. */
/*@ spec f(p, l, n, x) {
  requires: (p == #p) * (l == long(#l)) * (n == long(#n)) * (x == int(#x)) *
            (0 <=# #x) * (#x <=# 255) * (0 <# #l) * ((#l + 1) <# #n) *
            ARRAY(#p, char, #l, #c) * ints_in(#c, 0, 255) * UNDEFS(#p p+ #l, #n - #l) * PERM(#p, Writable)
  ensures:  ARRAY(#p, char, #n, #d) * PERM(#p, Writable)
} */
void f(unsigned char *p, long l, long n, int x) { p[l] = (unsigned char)x; }
