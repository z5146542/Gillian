#include <stdlib.h>

/* A switch on an address: the memory gives a block no number, so there is no
   answer to which label it is. */
int main() {
  char *x = malloc(64);
  char *y = malloc(64);
  switch ((unsigned long)(x + 8)) {
  case 8:
    y[0] = 1;
    break;
  default:
    y[1] = 1;
  }
  return 0;
}
