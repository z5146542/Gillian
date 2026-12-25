// Two addresses in one object are equal if their offsets are, and one inside an object is not 0. Whether two in different
// objects are equal is not known: an object may start at another's end, or where another was. Nor is it known of an
// address outside its object whether it is 0. Each way stops.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *x = malloc(32), *y = malloc(32);
  unsigned long a = cheri_address_get(x), c = cheri_address_get(y);
#ifdef TWIN
  assert(a + 8 == cheri_address_get(x + 9));
#endif
#ifdef WAY
#if WAY == 1
  a = a == c;
#elif WAY == 2
  a = a + 32 != c;
#elif WAY == 3
  a = a - 8 == 0;
#elif WAY == 4
  a = a + 33 ? 1 : 0;
#elif WAY == 5
  a = a == 4096;
#endif
  return 0;
#endif
  assert(a + 8 == cheri_address_get(x + 8) && 8 + a == a + 8 && a != a + 1);
  assert(a != 0 && 0 != a + 32 && !(a == 0) && a && !!a && (_Bool)(long)a);
  assert(a - 8 == cheri_address_get(cheri_address_set(x, a - 8)) && a - 8 != a);
  return 0;
}
