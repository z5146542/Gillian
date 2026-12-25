#include <stdlib.h>

/* A switch on an address with one label and no default: whether the address is
   4096 has no answer, and the store under it is out of bounds. */
int main() {
  char *x = malloc(64);
  switch ((unsigned long)x) {
  case 4096:
    x[64] = 1;
  }
  return 0;
}
