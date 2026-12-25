// What a copy does with the tag of the capability at the start of a block. It is kept from a place for a
// capability to
// another. It is cleared by a copy to any other offset, so that the one from there back stores none; by one
// without the
// permission to load it; and by one that leaves out its last byte. A copy that may store no tag, or none of
// a local
// capability, may store one that is untagged or global.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  void **x = malloc(64), **y = malloc(64);
  *x = y;
  memcpy(y, x, 32);
  assert(cheri_tag_get(*y));
  char *off = (char *)y + 5;
  memcpy(off, x, 32);
  memcpy(y, off, 32);
  assert(!cheri_tag_get(*y));
  memcpy(y, x, 16);
  assert(cheri_tag_get(*y));
  void **no_cap_load = cheri_perms_clear(x, CHERI_PERM_LOAD_CAP);
  memcpy(y, no_cap_load, 16);
  assert(!cheri_tag_get(*y));
  memcpy(y, x, 16);
  memcpy(y, x, 15);
  assert(!cheri_tag_get(*y));
  memcpy(cheri_perms_clear(y, CHERI_PERM_STORE_CAP), no_cap_load, 16);
  assert(!cheri_tag_get(*y));
  memcpy(cheri_perms_clear(y, __CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__), x, 16);
  assert(cheri_tag_get(*y));
  free(x);
  free(y);
  return 0;
}
