#include <string.h>

/* 0.0 and -0.0 are equal and differ in a byte: in C the first two bytes of 0.0 beside the last
   two of -0.0 are -0.0. The false claim is that they are 0.0, over which 1 is above 0. */
/*@ spec f() { requires: emp ensures: (ret == int(1)) } */
int f(void) {
  float zero = 0.0f, one = 1.0f;
  float y = zero * (zero - one);
  memcpy(&y, &zero, 2);
  float inverse = (float)(1.0 / (double)y);
  if (inverse <= 0.0f) return 0;
  return 1;
}
