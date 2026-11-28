#include <gillian-c/gillian-c.h>

/* INT_MIN / -1 is undefined: the run must stop at the division, with an
   error that names it. The ASSERT is reached only by a tool that divides. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(x == -2147483647 - 1);
  int z = x / -1;
  ASSERT(0);
  return 0;
}
