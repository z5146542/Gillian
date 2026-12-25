#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

/* A block of a size that is an input: written, freed, not used again. */
int main(void)
{
  int n = nondet_int();
  __ESBMC_assume(1 <= n && n <= 1024);
  char *p = malloc(n);
  char *q = p;
  p[n - 1] = 1;
  free(p);
#ifdef TWIN
  p[0] = 2;
#endif
#ifdef TWIN2
  q[0] = 2;
#endif
  return 0;
}
