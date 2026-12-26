#include <stdlib.h>

/* Copies of values that may be undefined, through the casts to the narrow types: C lets
   a program copy an unsigned char that nothing has set. */
/*@ spec copy_char(d, s) {
  requires: (d == #d) * (s == #s) * UNDEFS(#d, 1) * PERM(#d, Freeable) *
            UNDEFS(#s, 1) * PERM(#s, Freeable)
  ensures:  UNDEFS(#d, 1) * PERM(#d, Freeable) * UNDEFS(#s, 1) * PERM(#s, Freeable)
} */
void copy_char(unsigned char *d, const unsigned char *s) { *d = *s; }

/*@ spec copy_short() { requires: emp ensures: (ret == int(0)) } */
int copy_short(void) {
  short *s = malloc(sizeof(short)), *d = malloc(sizeof(short));
  if (s && d)
    *d = *s;
  free(s);
  free(d);
  return 0;
}
