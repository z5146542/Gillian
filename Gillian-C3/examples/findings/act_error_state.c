/* A store that fails for some values of i and succeeds for others, run by
   bi-abduction (act). At 9f4297c6 the bug specification of h is written from
   the state before the store, so it holds no condition on i: it says every i
   fails, where the success specifications say h succeeds for i from 0 to 3.
   With the engine of this tree it is written from the state of the failing
   path, and holds the condition of the overrun, i below -8 or above 3. The bug
   specifications of call_h are those of h, used at its call. */
#include <stdlib.h>

void h(int i) {
  char *p = malloc(4);
  p[i] = 0;
  free(p);
}

void call_h(int i) { h(i); }
