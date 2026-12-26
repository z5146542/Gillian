/* A callee is given the first half of a stored pointer's bytes, and its caller
   states another value for what the pointer points at. */

/*@ spec hold(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ] ]) *
            PERM(#s, Freeable)
  ensures:  ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ] ]) *
            PERM(#s, Freeable)
} */
void hold(char *s, int *x) {}

/*@ spec keep() {
  requires: emp
  ensures:  (ret == int(8))
} */
int keep() {
  int x = 7;
  int *p = &x;
  hold((char *)&p, &x);
  return *p;
}
