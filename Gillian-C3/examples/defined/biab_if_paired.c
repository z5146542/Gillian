#include <string.h>

/* As biab_ret_paired.c, then tests the byte read. */
unsigned char g(unsigned char *a, unsigned char *b) {
  memcpy(b, a, 4);
  unsigned char x = a[1];
  __builtin_annot("assert [[bind #c]] ARRAY(a, char, 4, #c) * ints_in(#c, 0, 255)");
  if (x) return 1;
  return 0;
}
