#include <stdlib.h>
#ifdef TWIN
#define SIZE 2
#else
#define SIZE 4
#endif
// The store of an unset int asks for all its 4 bytes.
int main(void)
{
  int x, *p = malloc(SIZE);
  *p = x;
  free(p);
  return 0;
}
