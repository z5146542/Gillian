#include <stdlib.h>

/* Reads an int from a block after freeing it. */
int main() {
  int *p = malloc(sizeof(int));
  *p = 0;
  free(p);
  return *p;
}
