#include <string.h>

/* A function copies a part of a pointer that it is given, and which may be NULL: with the other
   part, its caller has the pointer. */
/*@ spec rest(d, s) {
  requires: (d == #d) * (s == #s) * UNDEFS(#d, 5) * PERM(#d, Freeable) *
            PART(#s, ptr, 3, 8, #v) * PERM(#s, #k) * (1 <=# #k)
  ensures:  PART(#d, ptr, 3, 8, #v) * PERM(#d, Freeable) * PART(#s, ptr, 3, 8, #v) * PERM(#s, #k)
} */
void rest(char *d, const char *s) { memcpy(d, s, 5); }

/*@ spec copy(q, p) {
  requires: (q == #q) * (p == #p) * (#q == ptr(#a, 0)) * UNDEFS(#q, 8) * PERM(#q, Freeable) *
            (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
  ensures:  (#q -> ptr(#l, #o)) * PERM(#q, Freeable) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
} */
void copy(char *q, char *p) {
  memcpy(q, p, 3);
  rest(q + 3, p + 3);
}

/*@ spec copy_null(q) {
  requires: (q == #q) * (#q == ptr(#a, 0)) * UNDEFS(#q, 8) * PERM(#q, Freeable)
  ensures:  (#q -> long(0)) * PERM(#q, Freeable)
} */
void copy_null(char *q) {
  char *null = 0;
  memcpy(q, &null, 3);
  rest(q + 3, (char *)&null + 3);
}
