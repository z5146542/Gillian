#include <stdlib.h>

/* Frees a const global, whose block CompCert makes readable only. */
const int g = 5;

int main() {
  free((void *)&g);
  return 0;
}
