#include <string.h>

/* As biab_ret_nofact.c, then asserts the four bytes defined, the fact paired. The
   assertion's consume, which the set does not decide, assumes the fact, and the
   paths on which the path condition already holds an unread byte undefined
   vanish. */
unsigned char g(unsigned char *a, unsigned char *b) {
  memcpy(b, a, 4);
  unsigned char x = a[1];
  __builtin_annot("assert [[bind #c]] ARRAY(a, char, 4, #c) * ints_in(#c, 0, 255)");
  return 0;
}
