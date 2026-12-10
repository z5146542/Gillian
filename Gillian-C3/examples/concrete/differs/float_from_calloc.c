/* A float read from calloc'd memory. In C it is 0. The runtime's calloc
   stores its zeros one byte at a time, and the port reads a float only at
   its own chunk or over a run of zeros allocated as one, so the read is
   undefined (examples/concrete/PORT.md). main returns 0, or the number of
   the first check that fails. */

#include <stdlib.h>

int main() {
  float *q = calloc(2, sizeof(float));
  long z = 5 * q[1];
  if (z != 0) return 1;
  free(q);
  return 0;
}
