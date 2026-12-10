#include <stdlib.h>

/* Reads the byte before a block, at the pointer's offset minus one. */
int main() {
  char *p = malloc(8);
  char *q = p - 1;
  return *q;
}
