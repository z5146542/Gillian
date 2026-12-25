#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
#include <cheriintrin.h>

/* A block of n bytes has the length n at least, and calloc's is zero. */
int main(void)
{
  int n = nondet_int(), i = nondet_int();
  __ESBMC_assume(2 <= n && n <= (int)sizeof(void *) + 1);
  __ESBMC_assume(0 <= i && i < n);
#ifdef TWIN
  char *a = malloc(n - 1);
#else
  char *a = malloc(n);
#endif
  assert(cheri_length_get(a) >= (unsigned long)n);
  char *b = calloc(n, 1);
  assert(b[i] == 0);
  free(a);
  free(b);
  return 0;
}
