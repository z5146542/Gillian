#include <assert.h>
// The store has the size of an int: the element beside it keeps its value.
int main(void)
{
  int x, a[2] = {1, 2};
  a[0] = x;
  assert(a[1] == 2);
#ifdef TWIN
  assert(a[0] == 1);
#endif
  return 0;
}
