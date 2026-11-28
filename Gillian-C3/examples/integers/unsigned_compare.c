#include <gillian-c/gillian-c.h>

/* -1 converted to unsigned int is UINT_MAX, above 0 and above 5. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(-2147483647 - 1 <= x);
  ASSUME(x <= 2147483647);
  ASSUME(x == -1);
  unsigned int u = x;
  ASSERT(u > 0u);
  unsigned int w = 5;
  ASSERT(w <= u);
  ASSERT(!(u <= w));
  return 0;
}
