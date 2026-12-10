/* Stores a float and reads it back. In C, 3 * 2.5f is 7.5, which converts to
   7; Gillian-C's concrete memory reads 2.5f back as about 1.9e-09
   (FINDINGS.md 2.21). main returns 0, or the number of the first check that
   fails. */

#include <stdlib.h>

int main() {
  float *q = malloc(2 * sizeof(float));
  q[1] = 2.5f;
  long z = 3 * q[1];
  if (z != 7) return 1;
  free(q);
  return 0;
}
