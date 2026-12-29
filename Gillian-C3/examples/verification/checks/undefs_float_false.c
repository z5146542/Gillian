/* The first half of an array's double, copied to undefined bytes, with the claim that
   these are still undefined. */
#include <string.h>

/*@ spec f(q, p) {
  requires: (q == #q) * (p == #p) * ARRAY(#p, float, 2, #x) * PERM(#p, Freeable) *
            UNDEFS(#q, 4) * PERM(#q, Freeable)
  ensures:  ARRAY(#p, float, 2, #x) * PERM(#p, Freeable) * UNDEFS(#q, 4) *
            PERM(#q, Freeable)
} */
void f(unsigned char *q, unsigned char *p) { memcpy(q, p, 4); }
