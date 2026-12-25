// Each division of an unknown number is a fork, and the engine counts it: a path with 101 of them is
// dropped at the limit of 100. A path that divides a negative number ends there.
#include <assert.h>
int nondet_int(void);
int main(void)
{
  for (int i = 0; i < 101; i++)
  {
    int n = nondet_int();
    __ESBMC_assume(-5 <= n && n <= 5);
    assert(n / 7 == 0);
    if (n < 0)
      break;
  }
  return 0;
}
