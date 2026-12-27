#include <string.h>

/* The second function of part_away.c, which puts back two bytes of the three. */
/*@ spec back(p, c) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * (c == #c) * ZEROS(#p, 3) *
            PART(#p p+ 3, ptr, 3, 8, ptr(#l, #o)) * PERM(#p, Freeable) *
            PART(#c, ptr, 0, 3, ptr(#l, #o)) * PERM(#c, Freeable)
  ensures:  (#p -> ptr(#l, #o)) * PERM(#p, Freeable) *
            PART(#c, ptr, 0, 3, ptr(#l, #o)) * PERM(#c, Freeable)
} */
void back(char *p, char *c) { memcpy(p, c, 2); }
