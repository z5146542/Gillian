#include <gillian-c/gillian-c.h>
#include <stdlib.h>

/* The block calloc gives ends at n * sz: reading the byte at offset 12 of a
   12-byte block is out of bounds, and the run must stop there. */
int main() {
  char *p = calloc(3, sizeof(int));
  char c = p[12];
  return c;
}
