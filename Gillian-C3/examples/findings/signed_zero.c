/* 0.0 and -0.0 are equal and are two values: 1 divided by each is another infinity. order is
   verified for two arguments that are one value, and with it f is, whose claim is false:
   compiled, f returns 1. */

/*@ spec order(x, y) {
  requires: (x == single(#v)) * (y == single(#v))
  ensures: (ret == int(0))
} */
int order(float x, float y) {
  float a = (float)(1.0 / (double)x), b = (float)(1.0 / (double)y);
  if (a <= b) return 0;
  return 1;
}

/*@ spec f() {
  requires: emp
  ensures: (ret == int(0))
} */
int f(void) {
  float zero = 0.0f, one = 1.0f;
  return order(zero, zero * (zero - one));
}
