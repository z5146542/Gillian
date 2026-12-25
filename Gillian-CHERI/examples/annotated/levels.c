#include <stdlib.h>

/* A specification has to state the level of what its function uses: 1 to load, 2 to store, 3
   to free. In WAY 1 to 3 one function uses more than its specification states. A global
   variable has level 2. */

/*@ spec keep(p, q) {
  requires: (p == #p) * (q == #q) * (p -> #old) * PERM(p, 1)
  ensures: (#p -> #old) * PERM(#p, 1)
} */
void keep(int **p, int *q)
{
#if WAY == 1
  *p = q;
#else
  int *old = *p;
#endif
}

/*@ spec through(p) {
  requires: (p == #p) * (p -> #q) * PERM(p, 1) * (#q -> int(#n)) * PERM(#q, 0)
  ensures: (#p -> #q) * PERM(#p, 1) * (#q -> int(#n)) * PERM(#q, 0)
} */
void through(int **p)
{
  int *q = *p;
#if WAY == 2
  int n = *q;
#endif
}

int cell;

/*@ spec release(q) {
  requires: (cell -g> int(#n)) * (q -m> int(#m))
  ensures: (cell -g> int(0))
} */
void release(int *q)
{
  cell = 0;
#if WAY == 3
  free(&cell);
#else
  free(q);
#endif
}
