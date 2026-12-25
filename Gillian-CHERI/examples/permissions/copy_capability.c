// A copy of a capability to where none may be stored.
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
int main(void)
{
  void **x = malloc(64), **y = malloc(64);
  *x = y;
  memcpy(cheri_perms_clear(y, CHERI_PERM_STORE_CAP), x, 16);
  return 0;
}
