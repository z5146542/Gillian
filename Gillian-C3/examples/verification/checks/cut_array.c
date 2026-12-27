#include <string.h>

/* Four ints copied in two pieces, 3 bytes and 13: the first int is cut, and put back whole. */
/*@ spec copy(q, p) {
  requires: (q == #q) * (p == #p) * ARRAY(#p, int, 4, #xs) * PERM(#p, Freeable) *
            ARRAY(#q, int, 4, #old) * PERM(#q, Freeable)
  ensures:  ARRAY(#p, int, 4, #xs) * PERM(#p, Freeable) *
            ARRAY(#q, int, 4, #xs) * PERM(#q, Freeable)
} */
void copy(char *q, const char *p) {
  memcpy(q, p, 3);
  memcpy(q + 3, p + 3, 13);
}
