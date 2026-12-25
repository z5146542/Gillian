#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
#include <cheriintrin.h>

/* The capability of n bytes at o, in a block of 16. */
int main(void)
{
  int o = nondet_int(), n = nondet_int(), i = nondet_int();
#ifdef TWIN2
  __ESBMC_assume(0 <= o && o < 16 && 1 <= n && n <= 17 - o);
#else
  __ESBMC_assume(0 <= o && o < 16 && 1 <= n && n <= 16 - o);
#endif
#ifdef TWIN
  __ESBMC_assume(0 <= i && i <= n);
#else
  __ESBMC_assume(0 <= i && i < n);
#endif
  char *buf = malloc(16);
  char *p = cheri_bounds_set(buf + o, n);
  p[i] = 1;
  assert(buf[o + i] == 1);
  free(buf);
  return 0;
}
