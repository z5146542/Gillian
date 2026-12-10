#include <stdlib.h>

/* Stores an int at an offset that is not a multiple of four. */
int main() {
  char *c = malloc(8);
  int *p = (int *)(c + 1);
  *p = 1;
  return 0;
}
