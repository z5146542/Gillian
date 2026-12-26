/* A callee is given one half of a stored pointer's bytes and gives it back: the
   caller's pointer is whole again. */

/*@ spec first(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ] ]) *
            PERM(#s, Freeable)
  ensures:  ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ] ]) *
            PERM(#s, Freeable)
} */
void first(char *s, int *x) {}

/*@ spec second(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Freeable)
  ensures:  ARRAY(#s, char, 4,
              [ [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Freeable)
} */
void second(char *s, int *x) {}

/*@ spec keep() {
  requires: emp
  ensures:  (ret == int(7))
} */
int keep() {
  int x = 7;
  int *p = &x;
  first((char *)&p, &x);
  second((char *)&p + 4, &x);
  return *p;
}
