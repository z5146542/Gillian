#include <gillian-c/gillian-c.h>

/* The right shift of an unsigned int shifts in zeros: (2^32 - 8) >> 1. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(x == -8);
  unsigned int u = x;
  ASSERT((u >> 1) == 2147483644u);
  return 0;
}
