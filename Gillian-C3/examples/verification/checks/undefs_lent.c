/* UNDEFS given back after its bytes were lent as an ARRAY of char. */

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
void f(unsigned char *p) { g(p, 8); }
