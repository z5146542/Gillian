#include <string.h>

/* Byte n of a stored pointer, for an n that is not known, is moved away and written over, and
   moved back after a loop: the pointer is the one that was there. */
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
  memcpy((char *)p + n, c, 1);
  return *p;
}
