#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

short nondet_short(void);

int main(void)
{
  int a = nondet_int(), b = nondet_int();
  short c = nondet_short(), d = nondet_short();
#ifndef TWIN
  __ESBMC_assume(0 <= a);
#endif
  __ESBMC_assume(-46340 <= a && a < b && b <= 46340);
  __ESBMC_assume(0 <= c && c < d);
  assert(a * a < b * b);
  assert(c * c < d * d);
  return 0;
}
