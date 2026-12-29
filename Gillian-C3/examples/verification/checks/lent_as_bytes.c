/* An int, a long and four ints, each lent as bytes to a function that gives the
   same bytes back. */

/*@ spec g(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ARRAY(#p, char, #n, #b) * PERM(#p, Freeable)
  ensures:  ARRAY(#p, char, #n, #b) * PERM(#p, Freeable)
} */
void g(unsigned char *p, long n) {}

/*@ spec one(p) {
  requires: (p == #p) * (#p -> int(#v)) * PERM(#p, Freeable)
  ensures:  (#p -> int(#v)) * PERM(#p, Freeable)
} */
void one(int *p) { g((unsigned char *)p, 4); }

/*@ spec wide(p) {
  requires: (p == #p) * (#p -> long(#v)) * PERM(#p, Freeable)
  ensures:  (#p -> long(#v)) * PERM(#p, Freeable)
} */
void wide(long *p) { g((unsigned char *)p, 8); }

/*@ spec four(p) {
  requires: (p == #p) * ARRAY(#p, int, 4, #f) * PERM(#p, Freeable)
  ensures:  ARRAY(#p, int, 4, #f) * PERM(#p, Freeable)
} */
void four(int *p) { g((unsigned char *)p, 16); }
