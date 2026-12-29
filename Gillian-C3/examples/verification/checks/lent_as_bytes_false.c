/* An int lent as bytes to a function that may give back others. */

/*@ spec g(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ARRAY(#p, char, #n, #b) * PERM(#p, Freeable)
  ensures:  ARRAY(#p, char, #n, #c) * PERM(#p, Freeable)
} */
void g(unsigned char *p, long n) {}

/*@ spec one(p) {
  requires: (p == #p) * (#p -> int(#v)) * PERM(#p, Freeable)
  ensures:  (#p -> int(#v)) * PERM(#p, Freeable)
} */
void one(int *p) { g((unsigned char *)p, 4); }
