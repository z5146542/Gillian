/* As paired.c, with the fact stated of a list equal to the array's, after the
   ARRAY, so that it does not pair. A specification's core predicates are produced
   in the reverse of their order in the text, so the fact enters first. The Rocq
   proves rd. */
/*@ spec rd(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * (out == #out) *
            ARRAY(#a, char, #n, #c) * (#d == #c) * ints_in(#d, 0, 255) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void rd(unsigned char *a, long n, unsigned char *out) { *out = a[0]; }
