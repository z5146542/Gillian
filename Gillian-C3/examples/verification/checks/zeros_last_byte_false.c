/* The second function of zeros_any_size.c, with a memset that does not reach the
   last byte. */
#include <stddef.h>
#include <string.h>

/*@ spec clear(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * UNDEFS(#p, #n) *
            PERM(#p, #k) * (2 <=# #k)
  ensures:  ZEROS(#p, #n) * PERM(#p, #k)
} */
void clear(char *p, size_t n) { memset(p, 0, n - 1); }
