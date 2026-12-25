// Each integer type wraps to its range, is cast to and is read back from memory.
#include <assert.h>
#include <limits.h>
#include <stdbool.h>
#include <stdlib.h>
#define KEEPS(type, value) (*(type *)x = (value), *(type *)x == (type)(value))
int main(void)
{
  int two = 200, minus = -1, wide = 65537, forty = 40000;
  long big = 2147483648, seven = 7;
  unsigned long top = 1ul << 63, none = 0;
  assert((signed char)two == -56 && (unsigned char)minus == 255 && (short)forty == -25536 && (unsigned short)wide == 1);
  assert((int)big == INT_MIN && (unsigned)minus == UINT_MAX);
  assert((long)top == LONG_MIN && (unsigned long)minus == ULONG_MAX);
  assert((signed char)seven == 7 && (unsigned char)seven == 7 && (short)seven == 7 && (unsigned short)seven == 7);
  assert((int)seven == 7 && (unsigned)seven == 7 && (unsigned long)seven == 7);
  assert((bool)none == 0 && (bool)(minus * 3) == 1);
  unsigned half = 65536;
  assert(half * half == 0 && none - 1 == ULONG_MAX);
  void *x = malloc(8);
  assert(KEEPS(signed char, -1) && KEEPS(unsigned char, 255) && KEEPS(short, -2) && KEEPS(unsigned short, 65535));
  assert(KEEPS(int, -3) && KEEPS(unsigned, UINT_MAX) && KEEPS(long, -4) && KEEPS(unsigned long, ULONG_MAX));
  *(unsigned char *)x = 255;
  assert(*(signed char *)x == -1);
  free(x);
  return 0;
}
