#include <string.h>

/* part_invariant.c, where the invariant names a part of another pointer. */
/*@ spec copy(q, p) {
  requires: (q == #q) * (p == #p) * (#q == ptr(#a, 0)) * UNDEFS(#q, 8) * PERM(#q, Freeable) *
            (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
  ensures:  (#q -> ptr(#l, #o)) * PERM(#q, Freeable) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
} */
void copy(char *q, const char *p) {
  int i = 0;
  memcpy(q, p, 3);
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# 3) * (q == #q) * "
                  "PART(#q, ptr, 0, 3, ptr(#l, 0)) * UNDEFS(#q p+ 3, 5) * PERM(#q, Freeable)");
  while (i < 3)
    i++;
  memcpy(q + 3, p + 3, 5);
}
