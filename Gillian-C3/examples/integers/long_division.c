#include <gillian-c/gillian-c.h>

/* Division and modulus on long truncate toward zero; on unsigned long they
   read 2^64 - 1. */
int main() {
  int x = __builtin_annot_intval("symb_int", x);
  ASSUME(x == -7);
  long a = x;
  ASSERT(a / 2L == -3L);
  ASSERT(a % 2L == -1L);
  unsigned long u = (unsigned long)(long)(-1);
  ASSERT(u / 2ul == 9223372036854775807ul);
  ASSERT(u % 10ul == 5ul);
  return 0;
}
