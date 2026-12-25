// The least long divided by -1: the quotient is no long.
#include <limits.h>
int main(void)
{
  long a = LONG_MIN, b = -1;
  long v = a / b;
  return 0;
}
