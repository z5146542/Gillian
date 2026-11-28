#include <gillian-c/gillian-c.h>

/* Integer division truncates toward zero: -7 / 2 is -3 and -7 % 2 is -1,
   for a literal and for a symbolic -7 alike. */
int main() {
  ASSERT(-7 / 2 == -3);
  ASSERT(-7 % 2 == -1);
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(-8 < x && x < -6);
  ASSERT(x / 2 == -3);
  ASSERT(x % 2 == -1);
  return 0;
}
