/* Two bytes of an int, each stored in the place of the other. */

/*@ spec f(p) {
  requires: (p == #p) * (#p -> int(#v)) * PERM(#p, Freeable)
  ensures:  (#p -> int(#v)) * PERM(#p, Freeable)
} */
void f(unsigned char *p) {
    unsigned char a = p[0];
    unsigned char b = p[1];
    p[0] = b;
    p[1] = a;
}
