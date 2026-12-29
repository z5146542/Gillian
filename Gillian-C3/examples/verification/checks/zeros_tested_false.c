/* The second function of zeros_back.c, without its test: the byte may be zero, and may
   be another. */

/*@ spec tested(p, n) {
  requires: (p == #p) * (n == int(#n)) * ZEROS(#p, 8) * PERM(#p, Freeable)
  ensures:  ZEROS(#p, 8) * PERM(#p, Freeable)
} */
void tested(unsigned char *p, int n) { p[3] = n; }
