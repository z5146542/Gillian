#include <string.h>

/* memcpy of a defined array of symbolic count; the copy given back defined. The
   Rocq proves f. */
/*@ spec f(d, s, n) {
  requires: (d == #d) * (s == #s) * (n == long(#n)) * (0 <# #n) *
            ARRAY(#s, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#s, Readable) *
            ARRAY(#d, char, #n, #t) * PERM(#d, Writable)
  ensures:  ARRAY(#s, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#s, Readable) *
            ARRAY(#d, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#d, Writable)
} */
void f(unsigned char *d, unsigned char *s, long n) { memcpy(d, s, n); }
