// A symbolic operand is shifted by a known amount and masked with 2^k - 1.
#include <assert.h>
unsigned nondet_uint(void);
int main(void)
{
  unsigned n = nondet_uint();
  assert((n << 4) % 16 == 0);
  assert((n & 4294967295u) == n && (n & 7) == n % 8);
  if (n < 268435456)
    assert(n << 4 == n * 16);
  return 0;
}
