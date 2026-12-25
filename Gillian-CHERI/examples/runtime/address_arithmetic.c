// Where C computes with the number of an address, which is not known: each way stops.
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
#ifndef WAY
#define WAY 0
#endif
int main(void)
{
  char *x = malloc(16), *y = malloc(16);
  unsigned long a = cheri_address_get(x), b = cheri_address_get(y);
#if WAY == 0
  a = a + b;
#elif WAY == 1
  a = a - b;
#elif WAY == 2
  a = 8 - a;
#elif WAY == 3
  a = -a;
#elif WAY == 4
  a = a * 2;
#elif WAY == 5
  a = a / 2;
#elif WAY == 6
  a = 1ul << a;
#elif WAY == 7
  a = a >> 4;
#elif WAY == 8
  a = a > 1;
#elif WAY == 9
  memset(y, a, 1);
#endif
  return 0;
}
