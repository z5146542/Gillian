// An address is compared with an integer other than 0.
#include <stdlib.h>
int main(void)
{
  char *x = malloc(8);
  int v = (long)x == 1;
  return 0;
}
