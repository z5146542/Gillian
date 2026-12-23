/* As after.c, with the fact before the ARRAY: the ARRAY is produced first, plain,
   and its run is recorded when the fact enters. The Rocq proves rd. */
/*@ spec rd(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * (out == #out) *
            (#d == #c) * ints_in(#d, 0, 255) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void rd(unsigned char *a, long n, unsigned char *out) { *out = a[0]; }
