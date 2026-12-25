#include <stdlib.h>

/* calloc of any number of elements. It gives NULL where the number of bytes is not
   below 2^64, which a function that uses the block has to test for. */

/*@ spec f(n) {
  requires: (n == long(#n)) * (0 <=# #n)
  ensures: emp
} */
void f(size_t n) { free(calloc(n, sizeof(int))); }

/*@ spec first(n) {
  requires: (n == long(#n)) * (0 <# #n)
  ensures: (ret == int(0))
} */
int first(size_t n)
{
  int *p = calloc(n, sizeof(int)), x;
#ifndef TWIN
  if (p == NULL)
    return 0;
#endif
  x = p[0];
  free(p);
  return x;
}
