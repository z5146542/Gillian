/* Bytes of two floats side by side: the low half of the double 5.0 copied over
   that of 7.0. C defines the double as the one those bytes encode, which is 7.0
   as both low halves are zero, so the program returns 0. This instance keeps a
   float's bytes as bytes of that float, and reads a float over bytes of two of
   them as undefined, so the conversion after the read stops the run
   (examples/concrete/PORT.md).
   main returns 0, or the number of the first check that fails. */

#include <string.h>

int main() {
  double x = 5.0, y = 7.0;
  memcpy(&y, &x, 4);
  if ((long)y != 7) return 1;
  return 0;
}
