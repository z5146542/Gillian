#include <stdlib.h>

/* A switch on an int nobody stored. */
int main() {
  int *p = malloc(sizeof(int));
  switch (*p) {
  case 1:
    return 0;
  }
  return 0;
}
