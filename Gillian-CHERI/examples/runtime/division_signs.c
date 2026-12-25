// The four cases of the signs of two unknown numbers.
#include <assert.h>
int nondet_int(void);
int main(void)
{
  int x = nondet_int(), y = nondet_int();
  __ESBMC_assume(-20 <= x && x <= 20);
  __ESBMC_assume(y == 7 || y == -7);
  int q = x / y, r = x % y;
  if (y == 7)
    assert(x == q * 7 + r);
  else
    assert(x == q * -7 + r);
  if (0 <= x)
    assert(0 <= r && r < 7);
  else
    assert(-7 < r && r <= 0);
  return 0;
}
