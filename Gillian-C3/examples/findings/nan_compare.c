/* A NaN is neither above nor below 0, so C runs neither return. exec returns 1. */
int main() {
  float zero = 0.0f;
  double q = 0.0 / (double)zero;
  float n = (float)q;
  if (n >= 0.0f) return 1;
  if (n <= 0.0f) return 2;
  return 0;
}
