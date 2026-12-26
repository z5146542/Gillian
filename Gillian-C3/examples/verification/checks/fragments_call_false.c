/* A caller that holds one byte of a pointer passes it on, and states a value it
   does not return. */

/*@ spec hold(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 1,
              [ [ #l, #o * 8 + 0 ] ]) *
            PERM(#s, Freeable)
  ensures:  ARRAY(#s, char, 1,
              [ [ #l, #o * 8 + 0 ] ]) *
            PERM(#s, Freeable)
} */
void hold(char *s, int *x) {}

/*@ spec pass(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) * (x -> int(#v)) * PERM(x, Freeable) *
            ARRAY(#s, char, 1,
              [ [ #l, #o * 8 + 0 ] ]) *
            PERM(#s, Freeable)
  ensures:  (ret == int(1))
} */
int pass(char *s, int *x) {
  int y = *x;
  hold(s, x);
  return 0;
}
