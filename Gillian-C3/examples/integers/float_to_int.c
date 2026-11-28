#include <gillian-c/gillian-c.h>

/* A conversion from double to int truncates toward zero, as integer
   division does: (int)(x / 2.0) is x / 2. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(-10 <= x && x <= 10);
  double d = x / 2.0;
  int t = (int)d;
  int q = x / 2;
  ASSERT(t == q);
  return 0;
}
