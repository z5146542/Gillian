#include <string.h>

/* A double copied in two pieces with a loop between them is the double. */
/*@ spec copy(q, p) {
  requires: (q == #q) * (p == #p) * (#p -> float(#x)) * PERM(#p, Freeable) *
            (#q -> float(#y)) * PERM(#q, Freeable)
  ensures:  (#p -> float(#x)) * PERM(#p, Freeable) * (#q -> float(#x)) * PERM(#q, Freeable)
} */
void copy(char *q, const char *p) {
  int i = 0;
  memcpy(q, p, 3);
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# 3)");
  while (i < 3)
    i++;
  memcpy(q + 3, p + 3, 5);
}
