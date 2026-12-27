#include <string.h>

/* The first three bytes of a pointer are kept elsewhere and written over, and another function
   puts them back. Its place has to be aligned for a pointer, which no PART says. */
/*@ spec away(p, c) {
  requires: (p == #p) * (c == #c) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable) *
            UNDEFS(#c, 3) * PERM(#c, Freeable)
  ensures:  ZEROS(#p, 3) *
            PART(#p p+ 3, ptr, 3, 8, ptr(#l, #o)) * PERM(#p, Freeable) *
            PART(#c, ptr, 0, 3, ptr(#l, #o)) * PERM(#c, Freeable)
} */
void away(char *p, char *c) {
  memcpy(c, p, 3);
  memset(p, 0, 3);
}

/*@ spec back(p, c) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * (c == #c) * ZEROS(#p, 3) *
            PART(#p p+ 3, ptr, 3, 8, ptr(#l, #o)) * PERM(#p, Freeable) *
            PART(#c, ptr, 0, 3, ptr(#l, #o)) * PERM(#c, Freeable)
  ensures:  (#p -> ptr(#l, #o)) * PERM(#p, Freeable) *
            PART(#c, ptr, 0, 3, ptr(#l, #o)) * PERM(#c, Freeable)
} */
void back(char *p, char *c) { memcpy(p, c, 3); }

/* The place kept in may be one where no pointer could lie. */
/*@ spec unaligned(p) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
  ensures:  (ret == ptr(#l, #o)) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
} */
int *unaligned(int **p) {
  struct {
    char before;
    char bytes[3];
  } s;
  away((char *)p, s.bytes);
  back((char *)p, s.bytes);
  return *p;
}
