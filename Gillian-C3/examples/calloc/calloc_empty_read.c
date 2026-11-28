#include <gillian-c/gillian-c.h>
#include <stdlib.h>

/* calloc of zero bytes gives a block with no bytes: reading its first byte is
   out of bounds, and the run must stop there. */
int main() {
  char *p = calloc(0, sizeof(int));
  char c = p[0];
  return c;
}
