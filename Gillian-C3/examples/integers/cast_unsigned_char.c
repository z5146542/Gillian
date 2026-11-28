#include <gillian-c/gillian-c.h>

/* A conversion to unsigned char reduces modulo 256: 300 becomes 44. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(x == 300);
  unsigned char c = (unsigned char)x;
  ASSERT(c == 44);
  return 0;
}
