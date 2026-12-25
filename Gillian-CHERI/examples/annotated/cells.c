#include <stdlib.h>

/* Cells that hold a pointer, and a pointer to such a cell. */

/*@ spec through(p) {
  requires: (p == #p) * (p -> #q) * PERM(p, #k) * (1 <=# #k) *
            (#q -> int(#n)) * PERM(#q, #j) * (1 <=# #j)
  ensures: (ret == int(#n)) * (#p -> #q) * (#q -> int(#n)) * PERM(#p, #k) * PERM(#q, #j)
} */
int through(int **p)
{
#ifdef TWIN
  return **p + 1;
#else
  return **p;
#endif
}

/*@ spec store(p, q) {
  requires: (p == #p) * (q == #q) * (p -> #old) * PERM(p, #k) * (2 <=# #k)
  ensures: (#p -> #q) * PERM(#p, #k)
} */
void store(int **p, int *q)
{
#ifdef TWIN
  *p = q + 1;
#else
  *p = q;
#endif
}

/*@ spec fresh() {
  requires: emp
  ensures: (ret -m> int(5))
} */
int *fresh(void)
{
  int *p = malloc(sizeof(int));
#ifdef TWIN
  *p = 6;
#else
  *p = 5;
#endif
  return p;
}

/*@ spec release(p) {
  requires: (p -m> #q)
  ensures: emp
} */
void release(int **p) { free(p); }

/*@ spec heap() {
  requires: emp
  ensures: (ret == int(5))
} */
int heap(void)
{
  int **p = malloc(sizeof(int *)), *q = fresh();
  *p = NULL;
  store(p, q);
  int n = through(p);
  release(p);
  free(q);
#ifdef TWIN
  return n + 1;
#else
  return n;
#endif
}
