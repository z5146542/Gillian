#include <gillian-c/gillian-c.h>
#include <stdlib.h>

/* calloc gives a block of exactly n * sz bytes, all zero, which free takes
   back: for a non-zero size, a symbolic one and a zero one. The body run here
   is the one runtime/stdlib_archi64_verif.gil specifies. */
int main() {
  int *p = calloc(3, sizeof(int));
  ASSERT(p[0] == 0 && p[1] == 0 && p[2] == 0);
  unsigned char *b = (unsigned char *)p;
  for (int i = 0; i < 12; i++)
    ASSERT(b[i] == 0);
  free(p);

  int n = __builtin_annot_intval("symb_int", n);
  ASSUME(1 <= n && n <= 4);
  char *q = calloc(n, 2);
  ASSERT(q[2 * n - 1] == 0);
  free(q);

  int *e = calloc(0, sizeof(int));
  free(e);
  return 0;
}
