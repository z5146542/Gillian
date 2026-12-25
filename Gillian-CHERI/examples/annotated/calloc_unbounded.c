#include <stdlib.h>

/* The caller has to know that the product stays below 2^63. */

/*@ spec f(n) {
  requires: (n == long(#n)) * (0 <=# #n)
  ensures: emp
} */
void f(size_t n) { free(calloc(n, sizeof(int))); }
