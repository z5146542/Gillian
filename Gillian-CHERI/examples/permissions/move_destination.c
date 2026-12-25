// A copy to a capability without the permission to store.
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  int *x = malloc(32), *y = malloc(32);
  *x = 7;
  memcpy(cheri_perms_clear(y, CHERI_PERM_STORE), x, 32);
  return 0;
}
