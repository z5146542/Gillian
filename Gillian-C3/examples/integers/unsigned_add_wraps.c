#include <gillian-c/gillian-c.h>

/* Unsigned addition is modulo 2^32: UINT_MAX + 1 is 0. */
int main() {
  unsigned int x = __builtin_annot_intval("symb_int", x);
  ASSUME(x == 4294967295u);
  unsigned int y = x + 1u;
  ASSERT(y == 0u);
  return 0;
}
