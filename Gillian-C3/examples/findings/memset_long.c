/* memset of 2^64 - 1 bytes over a block of 4, with a byte that is not 0: C's
   goes past the block. Both instances write nothing, and the run succeeds. */
#include <stdlib.h>
#include <string.h>

int main() {
  char *p = malloc(4);
  memset(p, 1, (size_t)-1);
  return 0;
}
