// The release of a global object, which no allocation gave.
#include <stdlib.h>
int n = 5;
int main(void)
{
  free(&n);
  return 0;
}
