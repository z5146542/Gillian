/* A load from a char array of symbolic count whose list the precondition states
   defined, the fact paired with its ARRAY. The Rocq proves rd. */
/*@ spec rd(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * (out == #out) *
            ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void rd(unsigned char *a, long n, unsigned char *out) { *out = a[0]; }
