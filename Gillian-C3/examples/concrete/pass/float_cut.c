/* A float and a double copied in pieces, each piece by a memcpy of its own: in
   halves, at places inside the elements of an array, and with one byte away
   while its place holds another. Side by side again the bytes are the float,
   and so they are for a NaN. main returns 0, or the number of the first check
   that fails. */

#include <string.h>

struct s {
  int a;
  double d;
};

int main() {
  double x = 5.0, y = 1.0;
  memcpy(&y, &x, 4);
  memcpy((char *)&y + 4, (char *)&x + 4, 4);
  if ((long)y != 5) return 1;

  float f = 2.5f, g = 1.0f;
  memcpy((char *)&g + 1, (char *)&f + 1, 2);
  memcpy(&g, &f, 1);
  memcpy((char *)&g + 3, (char *)&f + 3, 1);
  if ((long)(2 * g) != 5) return 2;

  float from[3] = {1.5f, 2.5f, 3.5f}, to[3] = {0.0f, 0.0f, 0.0f};
  memcpy(to, from, 6);
  memcpy((char *)to + 6, (char *)from + 6, 6);
  if ((long)(2 * to[0]) != 3) return 3;
  if ((long)(2 * to[1]) != 5) return 4;
  if ((long)(2 * to[2]) != 7) return 5;

  char away;
  memcpy(&away, (char *)&x + 6, 1);
  ((char *)&x)[6] = 0;
  memcpy((char *)&x + 6, &away, 1);
  if ((long)x != 5) return 6;

  struct s v = {7, 9.0}, w = {0, 0.0};
  memcpy(&w, &v, 10);
  memcpy((char *)&w + 10, (char *)&v + 10, sizeof v - 10);
  if (w.a != 7) return 7;
  if ((long)w.d != 9) return 8;

  float zero = 0.0f;
  double nan = 0.0 / (double)zero, m = 1.0;
  memcpy(&m, &nan, 4);
  memcpy((char *)&m + 4, (char *)&nan + 4, 4);
  float n = (float)m;
  if (n <= 0.0f) return 9;
  if (0.0f <= n) return 10;
  return 0;
}
