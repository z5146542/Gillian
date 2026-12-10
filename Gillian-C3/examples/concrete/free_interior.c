#include <stdlib.h>

/* Frees a pointer into the middle of a block. */
int main() {
  int *p = malloc(4 * sizeof(int));
  free(p + 1);
  return 0;
}
