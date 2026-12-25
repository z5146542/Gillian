// An int that nothing was stored to, and one with no value: each is assigned, passed and returned, and the
// program computes with
// neither.
#include <stdlib.h>
static int same(int v)
{
  int w = v;
  return w;
}
int main(void)
{
  int *p = malloc(4);
  int y = *p, z;
  y = same(y);
  z = same(z);
  return 0;
}
