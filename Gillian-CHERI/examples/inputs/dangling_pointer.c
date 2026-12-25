#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

/* The copy of a pointer is read only if the block was not freed. */
int main(void)
{
  int v = nondet_int(), c = nondet_int();
  int *x = malloc(sizeof(int));
  *x = v;
  int *y = x;
  if (c != 0)
    free(x);
#ifndef TWIN
  if (c == 0)
#endif
    assert(*y == v);
  return 0;
}
