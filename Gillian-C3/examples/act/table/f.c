/* A short read two bytes on, then free ([BiAbductionChecks.v], the run of [f]):
   the permission, the short, the bound with the gap below the short
   ([m9_f_bounds_gap]), and the tail ([m9_f_tail]). */
#include <stdlib.h>

void f(char *p) {
  short x = *(short *)(p + 2);
  free(p);
}
