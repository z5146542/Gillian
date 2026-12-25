#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

int main(void)
{
  int a = nondet_int(), b = nondet_int();
  __ESBMC_assume(a == b);
#ifdef TWIN
  assert(a != b);
#else
  assert(a == b);
#endif
  return 0;
}
