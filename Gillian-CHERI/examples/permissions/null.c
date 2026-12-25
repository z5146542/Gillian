// A load from NULL.
#include <stddef.h>
int main(void)
{
  int *x = NULL;
  int v = *x;
  return 0;
}
