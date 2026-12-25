#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

int main(void)
{
  int a = nondet_int(), b = nondet_int();
#ifdef TWIN
  __ESBMC_assume(a == b);
#else
  __ESBMC_assume(0 <= b && a == b - 1);
#endif
  assert(a < b);
  return 0;
}
