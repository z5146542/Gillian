/* A float holds single precision: 2^24 + 1 is not a float, so adding 1.0f
   to 2^24 gives 2^24 back; and a float widened to a double and narrowed back
   is the same float. main returns 0, or the number of the first check that
   fails. */

float addf(float a, float b) { return a + b; }
int lef(float a, float b) { return a <= b; }
int gef(float a, float b) { return a >= b; }
double tod(float a) { return a; }

int main() {
  float big = 16777216.0f;
  float r = addf(big, 1.0f);
  if (!(lef(r, big) && gef(r, big))) return 1;
  float tenth = 0.1f;
  double d = tod(tenth);
  float back = (float)(d / 1.0);
  if (!(lef(back, tenth) && gef(back, tenth))) return 2;
  if (!(lef(tenth, 0.1f) && gef(tenth, 0.1f))) return 3;
  return 0;
}
