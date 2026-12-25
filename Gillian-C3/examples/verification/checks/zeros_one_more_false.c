/* The first function of zeros_any_size.c, with a block one byte longer. */
#include <stdlib.h>

/*@ spec make(n) {
  requires: (n == long(#n)) * (0 <# #n) * (#n <# 2305843009213693952)
  ensures:  (#b == ((4 * #n) + 1)) * MALLOCED(ret, #b) * ZEROS(ret, #b)
} */
int *make(size_t n) { return calloc(n, sizeof(int)); }
