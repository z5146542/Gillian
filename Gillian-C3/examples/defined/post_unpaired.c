/* As post_paired.c, with the fact stated of a list equal to the array's, so that
   it does not pair: the producer orders a postcondition's core predicates by name,
   so the array is produced before the fact. The Rocq proves rd. */
/*@ axiomatic spec fill(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * ARRAY(#a, char, #n, #c) * PERM(#a, Writable)
  ensures:  ARRAY(#a, char, #n, #e) * (#d == #e) * ints_in(#d, 0, 255) * PERM(#a, Writable)
} */
void fill(unsigned char *a, long n) {}
/*@ spec rd(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * (out == #out) *
            ARRAY(#a, char, #n, #c) * PERM(#a, Writable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, #n, #e) * PERM(#a, Writable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void rd(unsigned char *a, long n, unsigned char *out) { fill(a, n); *out = a[0]; }
