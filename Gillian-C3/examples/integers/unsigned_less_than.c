#include <gillian-c/gillian-c.h>

/* The unsigned < and >=, on UINT_MAX. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(x == -1);
  unsigned int u = x;
  ASSERT(!(u < 5u));
  ASSERT(u >= 5u);
  unsigned int w = 7u;
  ASSERT(w < u);
  return 0;
}
