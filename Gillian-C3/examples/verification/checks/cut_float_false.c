#include <string.h>

/* A double copied in two halves, stated to leave undefined memory. */
/*@ spec copy(q, p) {
  requires: (q == #q) * (p == #p) * (#p -> float(#x)) * PERM(#p, Freeable) *
            (#q -> float(#y)) * PERM(#q, Freeable)
  ensures:  (#p -> float(#x)) * PERM(#p, Freeable) * UNDEFS(#q, 8) * PERM(#q, Freeable)
} */
void copy(char *q, const char *p) {
  memcpy(q, p, 4);
  memcpy(q + 4, p + 4, 4);
}
