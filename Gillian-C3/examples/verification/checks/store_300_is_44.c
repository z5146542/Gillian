/* 300 converted to unsigned char and stored: the byte stored is 44, as C
   says. */

/*@ spec store(a, x) {
  requires: (a == #a) * (x == int(300)) * ARRAY(#a, char, 1, [ #t ]) * PERM(#a, Writable)
  ensures:  ARRAY(#a, char, 1, [ #u ]) * PERM(#a, Writable) * (#u == 44)
} */
void store(unsigned char *a, int x) { *a = (unsigned char)x; }
