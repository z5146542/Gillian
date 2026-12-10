#include <stdlib.h>

/* Frees a block twice. */
int main() {
  int *p = malloc(sizeof(int));
  free(p);
  free(p);
  return 0;
}
