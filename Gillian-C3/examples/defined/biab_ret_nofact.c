#include <string.h>

/* Copies four bytes, so that act's fix for the source is an array of four bytes of
   any content, and reads a[1]. */
unsigned char g(unsigned char *a, unsigned char *b) {
  memcpy(b, a, 4);
  unsigned char x = a[1];
  return 0;
}
