#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
#include <stdint.h>

int main(void)
{
  int x = nondet_int();
  __ESBMC_assume(2 < x);
#ifndef TWIN
  __ESBMC_assume(x <= 32767);
#endif
  int16_t y = x;
  assert(y > 2);
  return 0;
}
