#include <assert.h>
#include <stdlib.h>
int nondet_int(void);

/* Two conditions of which one holds, and a free under each. */
int main(void)
{
  int c = nondet_int();
  int *x = malloc(sizeof(int));
  *x = 3;
  if (c > 0)
    free(x);
#ifdef TWIN
  if (c <= 1)
#else
  if (c <= 0)
#endif
    free(x);
  return 0;
}
