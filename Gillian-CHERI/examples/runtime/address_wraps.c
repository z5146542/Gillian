// An address has 64 bits: a number near 2^64 added to it moves it back. A pointer moves in the same way, which C leaves
// undefined and the machine does.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *x = malloc(16);
  unsigned long a = cheri_address_get(x), b = cheri_address_get(x + 8);
  char *below = cheri_address_set(x, a + -4ul);
#ifdef TWIN
  assert(b + -8ul != a);
#endif
  assert(b + -8ul == a && a - -8ul == b);
  assert(a + (1ul << 63) + (1ul << 63) == a);
  assert(cheri_address_get(below) == a - 4);
  assert(cheri_base_get(below) + cheri_offset_get(below) == a - 4);
  assert(x + (1ul << 63) + (1ul << 63) == x && (int *)x + (1ul << 62) == (int *)x && x + 8 + -8ul == x);
  return 0;
}
