#include <string.h>

/* An invariant names the part of a pointer that is copied before the loop. */
/*@ spec copy(q, p) {
  requires: (q == #q) * (p == #p) * (#q == ptr(#a, 0)) * UNDEFS(#q, 8) * PERM(#q, Freeable) *
            (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
  ensures:  (#q -> ptr(#l, #o)) * PERM(#q, Freeable) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
} */
void copy(char *q, const char *p) {
  int i = 0;
  memcpy(q, p, 3);
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# 3) * (q == #q) * "
                  "PART(#q, ptr, 0, 3, ptr(#l, #o)) * UNDEFS(#q p+ 3, 5) * PERM(#q, Freeable)");
  while (i < 3)
    i++;
  memcpy(q + 3, p + 3, 5);
}
