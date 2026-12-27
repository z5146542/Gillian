#include <string.h>

/* One byte of an array of n ints is moved away and written over, and moved back after a loop:
   the array holds the list that it held, whether its elements are defined or not. */
/*@ spec defined(a, c, n) {
  requires: (a == #a) * (c == #c) * (n == long(#n)) * (1 <# #n) * (#n <# 1000) *
            ARRAY(#a, int, #n, #xs) * ints_in(#xs, -2147483648, 2147483647) * PERM(#a, Freeable) *
            UNDEFS(#c, 1) * PERM(#c, Freeable)
  ensures:  ARRAY(#a, int, #n, #xs) * ints_in(#xs, -2147483648, 2147483647) * PERM(#a, Freeable)
} */
void defined(char *a, char *c, long n) {
  int i = 0;
  memcpy(c, a + 1, 1);
  a[1] = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# 3)");
  while (i < 3)
    i++;
  memcpy(a + 1, c, 1);
}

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
  memcpy(a + 9, c, 1);
}
