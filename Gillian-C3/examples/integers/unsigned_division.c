#include <gillian-c/gillian-c.h>

/* Unsigned division and modulus, on UINT_MAX and on any value. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  unsigned int a = x;
  ASSUME(x == -1);
  ASSERT(a / 2u == 2147483647u);
  ASSERT(a % 10u == 5u);
  int y = __builtin_annot_intval("symb_int", y);
  unsigned int b = y;
  ASSERT(b / 3u <= 1431655765u);
  ASSERT(b % 7u < 7u);
  return 0;
}
