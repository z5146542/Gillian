#include <assert.h>
enum e { A, B }; enum n { M = -1, N };
struct s { enum e x; enum n y; char c; signed char d; short h; _Bool f; long l; int *p; };
enum e ge = B; char gc = 'a'; _Bool gf = 1; long gl = 7;
// Every kind of place that is stored to, each with a type of its own.
static int take(char c, _Bool f, enum e x, unsigned short u)
{
  char *a = &c; _Bool *b = &f; enum e *k = &x; unsigned short *w = &u;
  return *a + *b + *k + *w;
}
static char give(void) { return 'b'; }
int main(void)
{
  struct s v = {B, M, 'c', -1, 2, 1, 3, 0}, *p = &v;
  char r, *pr = &r;
  enum e z, *pz = &z;
  int i = 5;
  *pr = give(); *pz = i; p->x = A; p->c = i; p->f = i; p->l = i; p->h += 1; p->c++; p->f = p->c; *pz = p->x;
  assert(r == 98 && z == A && v.y == M && v.c == 6 && v.d == -1 && v.h == 3 && v.f == 1 && v.l == 5 && !v.p);
  assert(take(i, i, B, i) + (ge == B) + gc + gf + (int)gl == 118);
#ifdef TWIN
  assert(v.h == 2);
#endif
  return 0;
}
