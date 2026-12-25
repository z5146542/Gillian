#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

/* One element of three, at an index that is an input. */
int main(void)
{
  int *x = malloc(sizeof(int) * 3);
  int i = nondet_int();
#ifdef TWIN
  __ESBMC_assume(0 <= i && i <= 3);
#else
  __ESBMC_assume(0 <= i && i <= 2);
#endif
  x[i] = i;
  assert(x[i] == i);
  free(x);
  return 0;
}
