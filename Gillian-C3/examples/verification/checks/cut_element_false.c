#include <string.h>

/* The second function of cut_element.c, which moves the byte back to another place. */
/*@ spec any(a, c, n) {
  requires: (a == #a) * (c == #c) * (n == long(#n)) * (1 <# #n) * (#n <# 1000) *
            ARRAY(#a, long, #n, #xs) * PERM(#a, Freeable) * UNDEFS(#c, 1) * PERM(#c, Freeable)
  ensures:  ARRAY(#a, long, #n, #xs) * PERM(#a, Freeable)
} */
void any(char *a, char *c, long n) {
  int i = 0;
  memcpy(c, a + 9, 1);
  a[9] = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# 3)");
  while (i < 3)
    i++;
  memcpy(a + 10, c, 1);
}
