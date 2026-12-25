#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
#include <string.h>
#include <cheriintrin.h>

/* A capability copied through a place that cannot hold one has no tag. */
int main(void)
{
  int *n = calloc(sizeof(int), 1);
  int **a = malloc(sizeof(int *));
  *a = n;
  int **b = malloc(sizeof(int *) * 2);
  int **c = malloc(sizeof(int *));
  int k = nondet_int();
#ifdef TWIN
  __ESBMC_assume(0 <= k && k <= (int)sizeof(int *) - 1);
#else
  __ESBMC_assume(1 <= k && k <= (int)sizeof(int *) - 1);
#endif
  memcpy((char *)b + k, a, sizeof(int *));
  memcpy(c, (char *)b + k, sizeof(int *));
  assert(!cheri_tag_get(*c));
  assert(*c == *a);
  return 0;
}
