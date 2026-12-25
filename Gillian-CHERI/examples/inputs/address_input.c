// The addresses of an object of n bytes, for an input n and inputs i and d into it.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
unsigned long nondet_ulong(void);
int main(void)
{
  unsigned long n = nondet_ulong(), i = nondet_ulong(), d = nondet_ulong();
  __ESBMC_assume(0 < n && n <= 1000);
  char *x = malloc(n);
  unsigned long a = cheri_address_get(x);
  // for every i and d: 64 bits wrap
  assert(a + i - i == a && (a + i) - (a + d) == i - d && (a + i == a) == (i == 0));
#ifdef TWIN
  __ESBMC_assume(i <= n);
  assert(a + i < a + n);
#endif
#ifdef WAY
  // i may lead out of the object
  assert(a + i >= a);
#endif
  __ESBMC_assume(i < n && d < n);
  assert(a + i < a + n && (a + i < a + d) == (i < d) && a + i != 0);
  x[i] = 1;
  char *p = cheri_address_set(x, a + i);
  assert(*p == 1 && p - x == i);
  return 0;
}
