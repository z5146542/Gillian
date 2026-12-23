#include <string.h>

/* As biab_ret_nofact.c, then tests the byte read. */
unsigned char g(unsigned char *a, unsigned char *b) {
  memcpy(b, a, 4);
  unsigned char x = a[1];
  if (x) return 1;
  return 0;
}
