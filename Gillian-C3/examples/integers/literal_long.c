#include <gillian-c/gillian-c.h>

/* 2^62 is a positive long. */
int main() {
  long y = 0x4000000000000000L;
  ASSERT(0 < y);
  return 0;
}
