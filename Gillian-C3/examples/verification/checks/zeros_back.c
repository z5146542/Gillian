/* ZEROS claimed of bytes that no store of zeros left: a zero loaded and stored back,
   one that a test shows to be zero, null pointers, and zeros lent as an ARRAY. */

/*@ spec f(p) {
  requires: (p == #p) * ZEROS(#p, 8) * PERM(#p, Freeable)
  ensures:  ZEROS(#p, 8) * PERM(#p, Freeable)
} */
void f(unsigned char *p) {
    unsigned char c = p[1];
    p[1] = c;
}

/*@ spec tested(p, n) {
  requires: (p == #p) * (n == int(#n)) * ZEROS(#p, 8) * PERM(#p, Freeable)
  ensures:  ZEROS(#p, 8) * PERM(#p, Freeable)
} */
void tested(unsigned char *p, int n) {
    if (n == 0)
        p[3] = n;
}

/*@ spec nulls(p) {
  requires: (p == ptr(#a, 0)) * UNDEFS(p, 16) * PERM(p, Freeable)
  ensures:  (#p == ptr(#a, 0)) * ZEROS(#p, 16) * PERM(#p, Freeable)
} */
void nulls(int **p) {
    p[1] = 0;
    p[0] = 0;
}

/*@ spec first(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ARRAY(#p, char, #n, #b) * PERM(#p, Freeable)
  ensures:  ARRAY(#p, char, #n, #b) * PERM(#p, Freeable)
} */
void first(unsigned char *p, long n) {}

/*@ spec lent(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ZEROS(#p, #n) * PERM(#p, Freeable)
  ensures:  ZEROS(#p, #n) * PERM(#p, Freeable)
} */
void lent(unsigned char *p, long n) { first(p, n); }
