// calloc gives zeros, realloc keeps what fits and frees the old block, and free of NULL does nothing.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  int *x = calloc(2, 4);
  assert(x[0] == 0 && x[1] == 0);
  x[0] = 5;
  x[1] = 6;
  x = realloc(x, 16);
  assert(x[0] == 5 && x[1] == 6 && cheri_length_get(x) == 16);
  x = realloc(x, 4);
  assert(x[0] == 5 && cheri_length_get(x) == 4);
  free(x);
  assert(!cheri_tag_get(x));
  long *y = realloc(NULL, 8);
  *y = 9;
  free(y);
  free(NULL);
  return 0;
}
