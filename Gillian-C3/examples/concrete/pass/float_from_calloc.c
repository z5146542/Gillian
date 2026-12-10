/* A float and a double read from calloc'd memory, whose zeros the runtime
   stores one byte at a time: each reads 0. main returns 0, or the number of
   the first check that fails. */

#include <stdlib.h>

int main() {
  float *q = calloc(2, sizeof(float));
  long z = 5 * q[1];
  if (z != 0) return 1;
  free(q);
  double *d = calloc(2, sizeof(double));
  if ((long)(d[1] + 1.0) != 1) return 2;
  free(d);
  return 0;
}
