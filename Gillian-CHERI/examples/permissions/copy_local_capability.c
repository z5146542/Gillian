// A copy of a capability that is not global to where no local one may be stored.
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  void **x = malloc(64), **y = malloc(64);
  *x = cheri_perms_clear(y, __CHERI_CAP_PERMISSION_GLOBAL__);
  memcpy(cheri_perms_clear(y, __CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__), x, 16);
  return 0;
}
