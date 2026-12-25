// Differences, comparisons and casts of pointers, and the intrinsics.
#include <assert.h>
#include <cheriintrin.h>
#include <stdbool.h>
#include <stdlib.h>
// The runtime's own numbers for the six permissions, which the header of the suite cheri-c-tests uses too.
int i__builtin_cheri_perms_get(void *cap, int which);
int main(void)
{
  int *x = malloc(32), *y = malloc(32), *z = x + 5, *w = z - 2, *n = NULL;
  assert(z - x == 5 && x - z == -5 && w - x == 3);
  assert(x < z && !(z < x) && !(x < x) && x <= z && !(z <= x) && x <= x);
  assert(!(x > z) && z > x && !(x > x) && !(x >= z) && z >= x && x >= x);
  assert(!(x == z) && !(z == x) && x == x && x != z && z != x && !(x != x));
  assert(x != y && x != n && n == n && n + 1 != n && !(bool)n && (bool)x);

  assert(cheri_offset_get(z) == 20 && cheri_length_get(z) == 32);
  assert((long)cheri_address_get(z) - (long)cheri_base_get(z) == 20 && cheri_address_get(z) > cheri_base_get(z));
  w = cheri_address_set(z, cheri_base_get(z) + 8);
  assert(cheri_offset_get(w) == 8 && w - x == 2);
  w = cheri_bounds_set(z, 13);
  assert(!cheri_tag_get(w) && cheri_length_get(w) == 13);
  assert(cheri_tag_get(cheri_bounds_set_exact(z, 12)) && !cheri_tag_get(cheri_tag_clear(z)));
  w = cheri_bounds_set(z, 12);
  assert(cheri_offset_get(w) == 0 && cheri_offset_get(w + 2) == 8);

  for (int i = 0; i < 6; i++)
    assert(i__builtin_cheri_perms_get(x, i) == 1 && i__builtin_cheri_perms_get(n, i) == 0);

  long a = (long)x;
  assert(a != (long)y && a == a && (bool)a && a + 8 - a == 8);
  assert(a != 0 && 0 != a && !(a == 0) && !(0 == a));
  long b = (long)n;
  assert(b == 0 && !(bool)b && !(b != 0));
  free(x);
  free(y);
  return 0;
}
