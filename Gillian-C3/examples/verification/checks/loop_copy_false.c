#include <stddef.h>

/* The loop of loop_copy.c, which stores another value. */
/*@ spec copy(d, s, n) {
  requires: (d == #d) * (s == #s) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            UNDEFS(#d, #n) * PERM(#d, Freeable) *
            ARRAY(#s, char, #n, #f) * PERM(#s, Freeable)
  ensures:  ARRAY(#d, char, #n, #f) * PERM(#d, Freeable) *
            ARRAY(#s, char, #n, #f) * PERM(#s, Freeable)
} */
void copy(unsigned char *d, const unsigned char *s, size_t n) {
  size_t i = 0;
  __builtin_annot(
      "invariant: [[bind i, #i, #x, #y]] (i == long(#i)) * (0 <=# #i) * (#i <=# #n) * "
      "(d == #d) * (s == #s) * (n == long(#n)) * "
      "(#f == (#x @ #y)) * ((len #x) == #i) * ((len #y) == #n - #i) * "
      "ARRAY(#d, char, #i, #x) * UNDEFS(#d p+ #i, #n - #i) * PERM(#d, Freeable) * "
      "ARRAY(#s, char, #n, #f) * PERM(#s, Freeable)");
  while (i < n) {
    d[i] = 7;
    i++;
  }
}
