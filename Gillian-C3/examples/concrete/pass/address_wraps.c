/* An address is a number below 2^64, and its arithmetic is modulo 2^64: moved
   by 2^63 twice, up or down, it is where it was, as an unsigned long and as a
   pointer. main returns 0, or the number of the first check that fails. */

#include <stdlib.h>

int main() {
  char *x = malloc(64);
  unsigned long a = (unsigned long)x, h = 1ul << 63;
  if (!(a + h + h == a)) return 1;
  if (!(a + h + h >= a)) return 2;
  if (!(a - h - h == a)) return 3;
  if (!(h + (h + a) == a)) return 4;
  if (!(x + h + h == x)) return 5;
  if (!(x - h - h == x)) return 6;
  return 0;
}
