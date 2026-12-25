// A mask that keeps more of an address than the bits below a block's alignment.
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *x = malloc(8);
  size_t v = cheri_address_get(x) & 31;
  return 0;
}
