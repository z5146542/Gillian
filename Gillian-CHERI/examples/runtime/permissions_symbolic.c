// A mask that is an input.
#include <cheriintrin.h>
#include <stdlib.h>
int nondet_int(void);
int main(void)
{
  char *x = malloc(32);
  int m = nondet_int();
  __ESBMC_assume(0 <= m && m < 128);
  char *y = cheri_perms_and(x, (size_t)m);
  return 0;
}
