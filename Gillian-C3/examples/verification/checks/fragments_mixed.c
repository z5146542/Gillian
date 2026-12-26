/* An array of a pointer's byte and an integer: refused by name. */

/*@ spec none(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 2, [ [ #l, #o * 8 ], 7 ]) *
            PERM(#s, Freeable)
  ensures:  (ret == int(0))
} */
int none(char *s, int *x) { return 0; }
