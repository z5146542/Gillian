/* A byte of an array's element, loaded and stored back; and an int copied one
   byte at a time, in no order. */

/*@ spec f(p) {
  requires: (p == #p) * ARRAY(#p, int, 4, #f) * PERM(#p, Freeable)
  ensures:  ARRAY(#p, int, 4, #f) * PERM(#p, Freeable)
} */
void f(unsigned char *p) {
    unsigned char c = p[1];
    p[1] = c;
}

/*@ spec g(q, p) {
  requires: (q == #q) * (p == #p) * (#p -> int(#v)) * PERM(#p, Freeable) *
            (#q -> int(#w)) * PERM(#q, Freeable)
  ensures:  (#p -> int(#v)) * PERM(#p, Freeable) * (#q -> int(#v)) *
            PERM(#q, Freeable)
} */
void g(unsigned char *q, unsigned char *p) {
    q[3] = p[3];
    q[1] = p[1];
    q[0] = p[0];
    q[2] = p[2];
}
