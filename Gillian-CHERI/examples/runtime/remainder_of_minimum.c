// The remainder of the least int by -1 is as undefined as the quotient.
#include <limits.h>
int main(void)
{
  int a = INT_MIN, b = -1;
  int v = a % b;
  return 0;
}
