// The order of two addresses. Inside one object, one past its end included, it is that of the offsets, wherever the
// object starts. Any other order depends on where it starts, or on which object comes first, and each way stops.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *x = malloc(32), *y = malloc(32);
  unsigned long a = cheri_address_get(x), b = cheri_address_get(x + 20), end = cheri_base_get(x) + cheri_length_get(x);
#ifdef TWIN
  assert(b <= a);
#endif
#ifdef WAY
#if WAY == 1
  a = a - 1 < a;
#elif WAY == 2
  a = end + 1 > a;
#elif WAY == 3
  a = a < cheri_address_get(y);
#elif WAY == 4
  a = (long)a < (long)b;
#elif WAY == 5
  a = cheri_address_get(cheri_tag_clear(x)) < b;
#endif
  return 0;
#endif
  assert(a < b && b < end && a <= a && !(b < a) && b >= a && end > b);
  int n = 0;
  for (unsigned long i = a; i < end; i += 8)
    n++;
  assert(n == 4);
  return 0;
}
