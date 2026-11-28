#include <gillian-c/gillian-c.h>

/* Division by zero is undefined: the run must stop at the division, with an
   error that names it. The ASSERT is reached only by a tool that divides. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(x == 0);
  int z = 5 / x;
  ASSERT(0);
  return 0;
}
