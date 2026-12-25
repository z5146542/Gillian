// Everything that the other programs of this directory are refused, each with what it needs. A load needs
// no permission to
// store, nor a store one to load. A capability that is loaded without the permission for it comes without
// its tag.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  int *x = malloc(32), *y = malloc(32);
  *x = 7;
  int *no_store = cheri_perms_clear(x, CHERI_PERM_STORE);
  assert(*no_store == 7);
  int *no_load = cheri_perms_clear(y, CHERI_PERM_LOAD);
  *no_load = 8;
  memcpy(y, x, 32);
  assert(*y == 7);
  int *z = cheri_bounds_set(x + 2, 8);
  assert(cheri_tag_get(z));
  z[1] = 9;
  assert(z[1] == 9);

  int **p = (int **)x;
  *p = y;
  assert(*p == y && cheri_tag_get(*p));
  int **no_cap_load = cheri_perms_clear(p, CHERI_PERM_LOAD_CAP);
  int *untagged = *no_cap_load;
  assert(!cheri_tag_get(untagged));
  int **no_cap_store = cheri_perms_clear(p, CHERI_PERM_STORE_CAP);
  *no_cap_store = untagged;
  assert(!cheri_tag_get(*p));
  int **no_local = cheri_perms_clear(p, __CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__);
  *no_local = y;
  assert(*p == y && cheri_tag_get(*p));
  free(x);
  free(y);
  return 0;
}
