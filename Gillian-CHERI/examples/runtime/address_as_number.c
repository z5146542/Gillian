// An address, whose number is not known, as a distance, a size or a count: each way stops, and none takes the address's
// offset, which is 0 here, for the number.
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
#ifndef WAY
#define WAY 0
#endif
int main(void)
{
  char *x = malloc(16), *y = malloc(16);
  unsigned long a = cheri_address_get(x);
#if WAY == 0
  y = y + a;
#elif WAY == 1
  y = a + y;
#elif WAY == 2
  y = y - a;
#elif WAY == 3
  y = malloc(a);
#elif WAY == 4
  y = calloc(a, 1);
#elif WAY == 5
  y = calloc(1, a);
#elif WAY == 6
  y = realloc(y, a);
#elif WAY == 7
  memcpy(y, x, a);
#elif WAY == 8
  memset(y, 0, a);
#elif WAY == 9
  y = cheri_bounds_set(y, a);
#endif
  return 0;
}
