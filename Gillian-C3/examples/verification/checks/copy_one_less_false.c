#include <stddef.h>
#include <string.h>

/* The copy of one byte less, stated to copy them all. The engine once replaced #f by a
   list that has #f in it, without end. */
/*@ spec copy(d, s, n) {
  requires: (d == #d) * (s == #s) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ARRAY(#d, char, #n, #old) * PERM(#d, Freeable) *
            ARRAY(#s, char, #n, #f) * PERM(#s, Freeable)
  ensures:  ARRAY(#d, char, #n, #f) * PERM(#d, Freeable) *
            ARRAY(#s, char, #n, #f) * PERM(#s, Freeable)
} */
void copy(char *d, const char *s, size_t n) { memcpy(d, s, n - 1); }
