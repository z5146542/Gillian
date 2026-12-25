#include <stdlib.h>

/* The number of bytes has to be below 2^64. calloc stops with an error where C's answers
   NULL. */

/*@ spec f(n) {
  requires: (n == long(#n)) * (0 <=# #n)
  ensures: emp
} */
void f(size_t n) { free(calloc(n, sizeof(int))); }
