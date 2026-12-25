// The permissions as a mask: a fresh block's; each one taken away; bits that are no permission here (2,
// 128, 1024); a second
// mask that gives nothing back; the least mask; a negative one; an untagged capability, which stays so; NULL.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
static void clear(char *x, size_t bit, size_t left)
{
  char *y = cheri_perms_and(x, ~bit);
  assert(cheri_perms_get(y) == left && cheri_perms_get(cheri_perms_clear(x, bit)) == left);
  assert(y == x && cheri_tag_get(y) && cheri_length_get(y) == 32 && cheri_offset_get(y) == 0);
}
int main(void)
{
  char *x = malloc(32);
  assert(cheri_perms_get(x) == 125);
  assert(cheri_perms_get(cheri_perms_and(x, -1)) == 125 && cheri_perms_get(cheri_perms_and(x, 125)) == 125);
  clear(x, __CHERI_CAP_PERMISSION_PERMIT_LOAD__, 121);
  clear(x, __CHERI_CAP_PERMISSION_PERMIT_STORE__, 117);
  clear(x, __CHERI_CAP_PERMISSION_PERMIT_LOAD_CAPABILITY__, 109);
  clear(x, __CHERI_CAP_PERMISSION_PERMIT_STORE_CAPABILITY__, 93);
  clear(x, __CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__, 61);
  clear(x, __CHERI_CAP_PERMISSION_GLOBAL__, 124);
  char *y = cheri_perms_and(x, 1174);
  assert(cheri_perms_get(y) == 20);
  y = cheri_perms_and(y, 24);
  assert(cheri_perms_get(y) == 16 && cheri_tag_get(y));
  assert(cheri_perms_get(cheri_perms_and(x, 0)) == 0 && cheri_perms_get(cheri_perms_and(x, -9)) == 117);
  char *u = cheri_tag_clear(x);
  assert(cheri_perms_get(u) == 125);
  u = cheri_perms_and(u, 4);
  assert(cheri_perms_get(u) == 4 && !cheri_tag_get(u));
  char *n = NULL;
  assert(cheri_perms_get(n) == 0 && cheri_perms_and(n, 125) == NULL && cheri_perms_get(cheri_perms_and(n, 125)) == 0);
  return 0;
}
