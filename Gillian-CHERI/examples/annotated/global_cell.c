#include <stdlib.h>

/* Specifications that say nothing of globals, and a caller that uses them on a global
   variable. */
static int *g;

/*@ spec keep(p, q) {
  requires: (p == #p) * (q == #q) * (p -> #old) * PERM(p, #k) * (2 <=# #k)
  ensures: (#p -> #q) * PERM(#p, #k)
} */
void keep(int **p, int *q)
{
#ifndef TWIN
  *p = q;
#endif
}

/*@ spec through(p) {
  requires: (p == #p) * (p -> #q) * PERM(p, #k) * (1 <=# #k) *
            (#q -> int(#n)) * PERM(#q, #j) * (1 <=# #j)
  ensures: (ret == int(#n)) * (#p -> #q) * PERM(#p, #k) * (#q -> int(#n)) * PERM(#q, #j)
} */
int through(int **p)
{
#ifdef TWIN
  return **p + 1;
#else
  return **p;
#endif
}

/*@ spec on_a_global() {
  requires: (g -g> #old)
  ensures: (ret == int(7)) * (g -g> #q) * (#q -m> int(7))
} */
int on_a_global(void)
{
  int *q = malloc(sizeof(int));
#ifdef TWIN
  *q = 8;
#else
  *q = 7;
#endif
  keep(&g, q);
  return through(&g);
}
