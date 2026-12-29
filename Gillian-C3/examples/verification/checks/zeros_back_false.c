/* The first function of zeros_back.c, with one more than the byte it loaded. */

/*@ spec f(p) {
  requires: (p == #p) * ZEROS(#p, 8) * PERM(#p, Freeable)
  ensures:  ZEROS(#p, 8) * PERM(#p, Freeable)
} */
void f(unsigned char *p) {
    unsigned char c = p[1];
    p[1] = c + 1;
}
