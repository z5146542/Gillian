#include <stdlib.h>

/* Stores past the end of a block where an address moved by 2^63 twice is the
   address again, which it is. */
int main() {
  char *x = malloc(64);
  unsigned long a = (unsigned long)x, h = 1ul << 63;
  if (a + h + h == a && a + h + h >= a && x + h + h == x)
    x[64] = 1;
  return 0;
}
