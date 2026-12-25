// calloc and memset of zeros, of a length that is an input: no round of a loop, so no path is dropped
#include <assert.h>
#include <stdlib.h>
#include <string.h>
unsigned nondet_uint(void);
int main(void)
{
  unsigned n = nondet_uint(), i = nondet_uint();
  if (i >= n)
    return 0;
  int *a = calloc(n, sizeof(int));
  assert(a[i] == 0);
  a[0] = 5;
  a[i] = 5;
#ifdef TWIN
  memset(a + i, 0, 4);
  assert(a[0] == 5);
#elif WAY == 1
  memset(a + i, 0, 4ul * n - 4ul * i + 1);
#else
  memset(a + i, 0, 4ul * n - 4ul * i);
  assert(a[i] == 0 && a[n - 1] == 0 && a[0] == (i == 0 ? 0 : 5));
#endif
  free(a);
  return 0;
}
