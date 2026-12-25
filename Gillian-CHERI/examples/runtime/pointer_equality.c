// Two pointers into different objects are unequal where both are inside: objects do not overlap. One at the end of its
// object may be where the other starts, and one outside may be anywhere, so each way stops. Pointers into one object are
// compared wherever they are, and NULL is equal to itself alone.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
char g[32], h[32];
void check(char *x, char *y)
{
  assert(x + 31 != y && y != x + 31 && !(x == y) && x + 31 != y + 31);
  assert(x + 32 != x + 16 && x + 32 == x + 32 && x - 1 != x && x + 40 != x);
  assert(x + 32 != NULL && NULL != x + 32 && !(x + 32 == NULL) && (_Bool)(x + 32));
  int n = 0;
  for (char *p = x; p != x + 32; p += 8)
    n++;
  assert(n == 4);
}
int main(void)
{
  char a[32], b[32];
  char *x = malloc(32), *y = malloc(32);
#ifdef TWIN
  assert(x + 32 == x + 16);
#elif defined(TWIN2)
  assert(x + 31 == y);
#endif
#ifdef WAY
  int e = 0;
#if WAY == 1
  e = x + 32 != y;
#elif WAY == 2
  e = b == a + 32;
#elif WAY == 3
  e = g + 32 != h;
#elif WAY == 4
  e = x == y - 1;
#elif WAY == 5
  e = (char *)cheri_bounds_set(x, 8) + 8 == y;
#elif WAY == 6
  e = cheri_tag_clear(x) == y;
#elif WAY == 7
  e = x == (char *)NULL + 4096;
#elif WAY == 8
  e = x == (char *)malloc(0);
#endif
  return e;
#endif
  check(x, y);
  check(a, b);
  check(g, h);
  check(a, g);
  return 0;
}
