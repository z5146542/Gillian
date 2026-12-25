// A copy from a capability without the permission to load.
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  int *x = malloc(32), *y = malloc(32);
  *x = 7;
  memcpy(y, cheri_perms_clear(x, CHERI_PERM_LOAD), 32);
  return 0;
}
