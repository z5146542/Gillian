// The store of a capability without the permission to store one.
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  int **x = malloc(32), *y = malloc(32);
  x = cheri_perms_clear(x, CHERI_PERM_STORE_CAP);
  *x = y;
  return 0;
}
