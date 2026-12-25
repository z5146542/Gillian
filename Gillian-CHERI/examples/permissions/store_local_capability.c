// The store of a capability that is not global, without the permission to store a local one.
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  int **x = malloc(32), *y = malloc(32);
  x = cheri_perms_clear(x, __CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__);
  *x = cheri_perms_clear(y, __CHERI_CAP_PERMISSION_GLOBAL__);
  return 0;
}
