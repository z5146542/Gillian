// An address has no number to compute with.
#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *x = malloc(32);
  size_t v = cheri_address_get(x) | 1;
  return 0;
}
