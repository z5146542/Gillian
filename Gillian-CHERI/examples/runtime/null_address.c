// An address that is derived from NULL is a number, an unsigned one.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *n = NULL;
  unsigned long below = cheri_address_get(cheri_address_set(n, -1ul)), above = cheri_address_get(cheri_address_set(n, 1));
#ifdef TWIN
  assert(below < above);
#endif
  assert(cheri_address_get(n) == 0 && cheri_base_get(cheri_address_set(n, 5)) == 0);
  assert(below > above && below + 2 == above && above - below == 2);
  assert(cheri_base_get(n) - 1 > 0);
  return 0;
}
