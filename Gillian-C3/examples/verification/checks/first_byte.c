#include <string.h>

/* The first byte of a char array of any length is copied out, and is a byte:
   the specification states the array's elements defined, in the range of
   unsigned char. */

/*@ spec first(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * (out == #out) *
            ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) *
            (0 <=# #u) * (#u <=# 255)
} */
void first(unsigned char *a, long n, unsigned char *out) {
  memcpy(out, a, 1);
}
