#include <gillian-c/gillian-c.h>

/* An int is at most INT_MAX. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSERT(x <= 2147483647);
  return 0;
}
