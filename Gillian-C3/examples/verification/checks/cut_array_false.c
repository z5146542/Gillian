#include <string.h>

/* cut_array.c, where the second copy starts one byte early. */
/*@ spec copy(q, p) {
  requires: (q == #q) * (p == #p) * ARRAY(#p, int, 4, #xs) * PERM(#p, Freeable) *
            ARRAY(#q, int, 4, #old) * PERM(#q, Freeable)
  ensures:  ARRAY(#p, int, 4, #xs) * PERM(#p, Freeable) *
            ARRAY(#q, int, 4, #xs) * PERM(#q, Freeable)
} */
void copy(char *q, const char *p) {
  memcpy(q, p, 3);
  memcpy(q + 3, p + 2, 13);
}
