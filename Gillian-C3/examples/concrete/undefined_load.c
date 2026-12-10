#include <stdlib.h>

/* Reads an int nobody stored, and branches on it. */
int main() {
  int *p = malloc(sizeof(int));
  int x = *p;
  if (x == 0)
    return 0;
  return 1;
}
