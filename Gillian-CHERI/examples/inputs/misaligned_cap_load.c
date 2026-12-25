#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
#include <string.h>

/* A capability copied to one of two slots, and loaded from there. */
int main(void)
{
  int *n = calloc(sizeof(int), 1);
  int **a = malloc(sizeof(int *));
  *a = n;
  int **b = malloc(sizeof(int *) * 2);
  int j = nondet_int();
#ifdef TWIN
  __ESBMC_assume(0 <= j && j <= (int)sizeof(int *));
  char *slot = (char *)b + j;
#else
  __ESBMC_assume(0 <= j && j <= 1);
  char *slot = (char *)(b + j);
#endif
  memcpy(slot, a, sizeof(int *));
  *a = *(int **)slot;
  assert(**a == 0);
  return 0;
}
