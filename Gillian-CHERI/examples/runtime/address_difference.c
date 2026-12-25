// The difference of two addresses in one object has the type that C gives it, unsigned for unsigned addresses.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  char *x = malloc(32), *z = x + 20;
  unsigned long a = (unsigned long)x, b = (unsigned long)z;
#ifdef TWIN
  assert(a - b < b - a);
#endif
#ifdef TWIN2
  assert((a - b) >> 63 == 0);
#endif
  assert(a - b > b - a && a - b == -20ul && b - a == 20);
  assert((a - b) >> 63 == 1 && (a - b) / 2 == 0x7ffffffffffffff6ul);
  assert(cheri_address_get(z) - cheri_base_get(z) == cheri_offset_get(z));
  assert((long)a - (long)b < 0 && ((long)a - (long)b) / 8 == -2);
  // a difference is a number, so it is a size and a distance
  memset(x, 1, b - a);
  assert(x[19] == 1 && x + (b - a) == z);
  return 0;
}
