// A string's length asks each byte whether it is 0, which a byte of a capability does not say.
#include <string.h>
int main(void)
{
  int x, *p = &x;
  size_t n = strlen((char *)&p);
  return 0;
}
