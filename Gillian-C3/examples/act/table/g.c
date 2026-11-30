/* The bi-abduction example CSE works through ([BiAbductionChecks.v], the
   derivation of [g]): a load through the argument, then free. From no
   precondition the run misses the permission ([m1_load]), the integer
   ([m4_load_size]), the bound ([m9_g_bounds]) and the tail past the integer
   ([m9_g_tail]). */
#include <stdlib.h>

void g(char *p) {
  int x = *(int *)p;
  free(p);
}
