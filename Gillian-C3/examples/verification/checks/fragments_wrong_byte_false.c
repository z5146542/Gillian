/* The callee asks for the second half of a pointer with byte 6 in the place of
   byte 7. */

/*@ spec hold(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 6 ] ]) *
            PERM(#s, Freeable)
  ensures:  ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 6 ] ]) *
            PERM(#s, Freeable)
} */
void hold(char *s, int *x) {}

/*@ spec keep() {
  requires: emp
  ensures:  (ret == int(7))
} */
int keep() {
  int x = 7;
  int *p = &x;
  hold((char *)&p + 4, &x);
  return *p;
}
