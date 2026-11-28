#include <gillian-c/gillian-c.h>

/* ~x is -x - 1 at both widths; > on long. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSERT(~x == -x - 1);
  long l = x;
  ASSERT(~l == -l - 1L);
  int y = __builtin_annot_intval("symb_int", y);
  long a = x, b = y;
  if (a > b)
    ASSERT(!(a <= b));
  else
    ASSERT(a <= b);
  return 0;
}
