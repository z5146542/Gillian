// A mask that is not one of an address's low bits.
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *x = malloc(8);
  size_t v = cheri_address_get(x) & 8;
  return 0;
}
