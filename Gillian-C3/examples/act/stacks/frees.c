/* free with no global variable: the fix is the bound and the block's cells,
   with no permission, and no specification has a level too low to free.

   A load after free is a use after free on either stack, at any offset. At an
   offset that may be misaligned, the full stack reports it once, since its
   first test is the level, which a freed block lacks; the stack without levels
   first takes the block's alignment test, and reports it on each side. */
#include <stdlib.h>

void release(int *p) { free(p); }

int after_free(int *p) {
  free(p);
  return *p;
}

int after_free_at(char *p, long k) {
  free(p);
  return *(int *)(p + k);
}
