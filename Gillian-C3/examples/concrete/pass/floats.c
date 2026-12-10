/* Floats, as far as the front end compiles them: a float and a double stored
   in a struct and loaded, the struct copied by assignment and by memcpy, and
   the operations Gillian-C's compiler translates (float + - * <= >=, double
   + /, and the conversions). A float compared for equality is compared with
   <= and >=, since == on floats is not translated. main returns 0, or the
   number of the first check that fails. */

#include <stdlib.h>
#include <string.h>

struct s {
  int a;
  float f;
  char c;
  double d;
  float g;
};

float addf(float a, float b) { return a + b; }
float subf(float a, float b) { return a - b; }
float mulf(float a, float b) { return a * b; }
int lef(float a, float b) { return a <= b; }
int gef(float a, float b) { return a >= b; }
int eqf(float a, float b) { return lef(a, b) && gef(a, b); }
double addd(double a, double b) { return a + b; }
double divd(double a, double b) { return a / b; }

int main() {
  struct s x;
  x.a = 3;
  x.f = 2.5f;
  x.c = 7;
  x.d = 4.0;
  x.g = 1.5f;
  struct s y = x;
  struct s *h = malloc(sizeof(struct s));
  memcpy(h, &y, sizeof(struct s));
  if (h->a != 3) return 1;
  if (h->c != 7) return 2;
  if (!eqf(h->f, 2.5f)) return 3;
  if ((int)h->f != 2) return 4;
  if ((long)(h->a * h->f) != 7) return 5;
  if ((unsigned long)(h->a * h->g) != 4) return 6;
  if ((int)h->d != 4) return 7;
  if (!eqf(addf(h->f, h->g), 4.0f)) return 8;
  if (!eqf(subf(h->f, h->g), 1.0f)) return 9;
  if (!eqf(mulf(h->f, 2.0f), 5.0f)) return 10;
  if (lef(h->f, h->g)) return 11;
  if ((int)addd(h->d, 0.5) != 4) return 12;
  if ((int)divd(h->d, 0.5) != 8) return 13;
  double dd = h->f;
  if ((int)addd(dd, dd) != 5) return 14;
  float back = (float)h->d;
  if (!eqf(back, 4.0f)) return 15;
  int i = 7;
  float fi = i;
  if ((int)fi != 7) return 16;
  long l = 9;
  double dl = l;
  if ((int)dl != 9) return 17;
  unsigned u = 3000000000u;
  double du = u;
  if ((unsigned)du != 3000000000u) return 18;
  float *p = malloc(2 * sizeof(float));
  p[1] = 2.5f;
  if ((int)(3 * p[1]) != 7) return 19;
  free(p);
  free(h);
  return 0;
}
