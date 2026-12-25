/* calloc, and a memset of zeros, of a size that is not known: verify runs the
   body of each, which stores the zeros at once. The zeros_*_false.c have a
   false claim each. */
#include <stdlib.h>
#include <string.h>

/*@ spec make(n) {
  requires: (n == long(#n)) * (0 <# #n) * (#n <# 2305843009213693952)
  ensures:  (#b == (4 * #n)) * MALLOCED(ret, #b) * ZEROS(ret, #b)
} */
int *make(size_t n) { return calloc(n, sizeof(int)); }

/*@ spec clear(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * UNDEFS(#p, #n) *
            PERM(#p, #k) * (2 <=# #k)
  ensures:  ZEROS(#p, #n) * PERM(#p, #k)
} */
void clear(char *p, size_t n) { memset(p, 0, n); }

/*@ spec any(n) {
  requires: (n == long(#n)) * (0 <=# #n)
  ensures:  emp
} */
void any(size_t n) { free(calloc(n, sizeof(int))); }
