/* undefs_lent.c, with a store to one of the bytes before they are lent. */

/*@ spec g(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ARRAY(#p, char, #n, #b) * PERM(#p, Freeable)
  ensures:  ARRAY(#p, char, #n, #b) * PERM(#p, Freeable)
} */
void g(unsigned char *p, long n) {}

/*@ spec f(p) {
  requires: (p == #p) * UNDEFS(#p, 8) * PERM(#p, Freeable)
  ensures:  UNDEFS(#p, 8) * PERM(#p, Freeable)
} */
void f(unsigned char *p) {
    p[5] = 0;
    g(p, 8);
}
