/* A float read over integer bytes that are not all zero: the int 1 copied
   into a float by memcpy. C defines the float as the one those bytes encode,
   about 1.4e-45, so the program returns 0. This instance reads a float over
   integer bytes as 0.0 where they are all zero and as undefined elsewhere, so
   the multiplication after the read stops the run (examples/concrete/PORT.md).
   main returns 0, or the number of the first check that fails. */

#include <string.h>

int main() {
  float f;
  int one = 1;
  memcpy(&f, &one, sizeof f);
  if ((long)(5 * f) != 0) return 1;
  return 0;
}
