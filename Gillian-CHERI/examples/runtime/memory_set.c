// memset writes the byte that its int converts to, and looks at nothing for no byte. Over a part of a
// capability it leaves none.
#include <assert.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  int *x = malloc(32);
  void **p = (void **)x;
  *p = x;
  assert(memset(x, -2, 6) == x);
  assert(*x == -16843010 && *(unsigned char *)x == 254);
#ifdef TWIN
  assert(*p != x);
#endif
  memset(x, 256, 32);
  assert(*p == NULL);
  memset(NULL, 1, 0);
  return 0;
}
