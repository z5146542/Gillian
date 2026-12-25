// Division truncates towards zero and a remainder has the dividend's sign; a right shift rounds down; | and
// ^ at the four
// types that C computes in.
#include <assert.h>
#include <limits.h>
int main(void)
{
  int a = 7, b = 2, least = INT_MIN, one = 1, zero = 0, five = -5;
  assert(a / b == 3 && a % b == 1 && -a / b == -3 && -a % b == -1);
  assert(a / -b == -3 && a % -b == 1 && -a / -b == 3 && -a % -b == -1);
  assert(least / one == INT_MIN && least % one == 0 && zero / five == 0 && zero % five == 0);
  unsigned u = UINT_MAX, two = 2, utop = 2147483648u;
  long l = LONG_MIN, m = INT_MIN, minus = -1;
  unsigned long ul = ULONG_MAX, top = 1ul << 63;
  assert(u / two == 2147483647 && u % two == 1);
  assert(l / 3 == -3074457345618258602 && l % 3 == -2 && m / minus == 2147483648 && m % minus == 0);
  assert(ul / top == 1 && ul % top == LONG_MAX);
  assert(-a >> 1 == -4 && minus >> 31 == -1 && utop >> 31ul == 1);
  assert(l >> 63 == -1 && ul >> 1 == LONG_MAX && a >> zero == 7);
  int c = 12, d = 10, e = -4;
  assert((c | d) == 14 && (e | 3) == -1 && (c ^ d) == 6 && (e ^ 3) == -1);
  assert((utop | u) == UINT_MAX && (utop ^ u) == 2147483647);
  assert((l | LONG_MAX) == -1 && (l ^ LONG_MAX) == -1);
  assert((ul | top) == ULONG_MAX && (ul ^ top) == LONG_MAX);
  return 0;
}
