// An address for a mask.
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *x = malloc(32);
  char *y = cheri_perms_and(x, cheri_address_get(x));
  return 0;
}
