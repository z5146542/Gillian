// A shift answers in its left operand's type and wraps; a mask is computed at every type; of an address
// only the low bits are.
#include <assert.h>
#include <cheriintrin.h>
#include <limits.h>
#include <stdlib.h>
int main(void)
{
  int one = 1, less = -3, seven = 7, a = 12, b = 10;
  unsigned uone = 1, three = 3;
  long lone = 1;
  unsigned long all = ULONG_MAX, top = 1ul << 63, zero = 0;
  assert(one << 9 == 512 && one << 31 == INT_MIN && less << 2 == -12 && seven << zero == 7);
  assert(uone << 31 == 2147483648u && three << 31 == 2147483648u);
  assert(lone << 63 == LONG_MIN && all << 63 == top);
  assert((a & b) == 8 && (-one & 255) == 255 && (-4 & (one - 3)) == -4 && (all & top) == top);
  unsigned char c = 255;
  c &= 15;
  assert(c == 15);
  char *x = malloc(32);
  assert((cheri_base_get(x) & 15) == 0);
  assert((cheri_address_get(x + 21) & 15) == 5 && (3 & (long)(x + 21)) == 1);
  assert((cheri_address_get(x - 1) & 7) == 7 && (cheri_address_get(x - 1) & 0) == 0);
  free(x);
  return 0;
}
