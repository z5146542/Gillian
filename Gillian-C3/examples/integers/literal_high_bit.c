#include <gillian-c/gillian-c.h>

/* 0x80000000 converted to int is INT_MIN (implementation-defined in C,
   and CompCert's choice). */
int main() {
  int x = 0x80000000;
  ASSERT(x < 0);
  return 0;
}
