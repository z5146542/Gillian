// A symbolic dividend and a symbolic number that is shifted. Each sign of the dividend is a path.
#include <assert.h>
int nondet_int(void);
int main(void)
{
  int n = nondet_int();
  __ESBMC_assume(-1000 <= n && n <= 1000);
  int r = n % 7;
  assert(n == n / 7 * 7 + r && n == n / -7 * -7 + r);
  if (0 <= n)
    assert(0 <= r && r < 7);
  else
    assert(-7 < r && r <= 0);
  int d = n - (n >> 2) * 4;
  assert(0 <= d && d < 4);
  return 0;
}
