#include <stdlib.h>

/* Reads the int one past the end of a block of four. */
int main() {
  int *p = malloc(4 * sizeof(int));
  p[0] = 1;
  int x = p[4];
  return x;
}
