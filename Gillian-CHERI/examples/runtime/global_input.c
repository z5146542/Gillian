// a[i] = v for an input v, and an input i from 0 to 2.
#include <assert.h>
int nondet_int(void);
int a[3];
int main(void)
{
  int i = nondet_int(), v = nondet_int();
  __ESBMC_assume(0 <= i && i <= 2);
  __ESBMC_assume(-1000 <= v && v <= 1000);
  a[i] = v;
  assert(a[i] == v);
  if (i != 0)
    assert(a[0] == 0);
  return 0;
}
