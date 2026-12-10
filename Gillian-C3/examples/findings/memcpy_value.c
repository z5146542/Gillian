#include <string.h>

/* Uses the pointer memcpy returns (FINDINGS.md 2.18). */
int main() {
  int a = 7;
  int b = 0;
  int *q = memcpy(&b, &a, sizeof(int));
  return *q - 7;
}
