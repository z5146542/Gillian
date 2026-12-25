/* calloc of a size that does not fit in a size_t, which gives NULL, with the claim
   that it gives a block. */
#include <stdlib.h>

/*@ spec too_large(n) {
  requires: (n == long(#n)) * (4611686018427387904 <=# #n) * (#n <# 9223372036854775808)
  ensures:  (ret == ptr(#l, 0)) * MALLOCED(ret, #b) * ZEROS(ret, #b)
} */
int *too_large(size_t n) { return calloc(n, sizeof(int)); }
