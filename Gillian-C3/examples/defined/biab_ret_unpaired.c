#include <string.h>

/* As biab_ret_paired.c, with the fact stated of a list equal to the array's, so
   that it does not pair. */
unsigned char g(unsigned char *a, unsigned char *b) {
  memcpy(b, a, 4);
  unsigned char x = a[1];
  __builtin_annot("assert [[bind #c, #d]] ARRAY(a, char, 4, #c) * (#d == #c) * ints_in(#d, 0, 255)");
  return 0;
}
