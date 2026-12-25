// An address is cast to an integer of four bytes.
#include <stdlib.h>
int main(void)
{
  char *x = malloc(8);
  int v = (int)(long)x;
  return 0;
}
