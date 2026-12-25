#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

/* A pointer that moves by an input and back can be freed. */
int main(void)
{
  int k = nondet_int();
  __ESBMC_assume(0 <= k && k <= 9);
  int *x = malloc(sizeof(int) * 10);
  x = x + k;
  *x = k;
#ifndef TWIN
  x = x - k;
#endif
  free(x);
  return 0;
}
