#include <string.h>

/* cut_pointer.c, where the byte is moved back to the place after its own. */
/*@ spec back(p, c, n) {
  requires: (p == #p) * (c == #c) * (n == long(#n)) * (0 <=# #n) * (#n <# 7) *
            (#p -> ptr(#l, #o)) * PERM(#p, Freeable) * UNDEFS(#c, 1) * PERM(#c, Freeable)
  ensures:  (ret == ptr(#l, #o)) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
} */
int *back(int **p, char *c, long n) {
  int i = 0;
  memcpy(c, (char *)p + n, 1);
  ((char *)p)[n] = 1;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# 3)");
  while (i < 3)
    i++;
  memcpy((char *)p + n + 1, c, 1);
  return *p;
}
