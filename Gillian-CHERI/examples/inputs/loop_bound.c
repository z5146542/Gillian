// Three integers are allocated and the first n are written, for an input n that bounds the loop.
#include <stdlib.h>
int nondet_int(void);
int main(void)
{
  int n = nondet_int();
#ifdef TWIN
  __ESBMC_assume(0 <= n && n <= 4);
#else
  __ESBMC_assume(0 <= n && n <= 3);
#endif
  int *x = malloc(3 * sizeof(int));
  for (int i = 0; i < n; i++)
    x[i] = i;
  return 0;
}
