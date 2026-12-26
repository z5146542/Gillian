/* A pointer's bytes in a list that a predicate names, unfolded in the body:
   refused by name where it is unfolded. */

/*@ pred nounfold bytes(p, l, o) {
  ARRAY(p, char, 2, #q) * (#q == [ [ l, o * 8 + 0 ], [ l, o * 8 + 1 ] ])
} */

/*@ spec none(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) * bytes(#s, #l, #o) *
            PERM(#s, Freeable)
  ensures:  (ret == int(0))
} */
int none(char *s, int *x) {
  __builtin_annot("unfold bytes(#s, #l, #o)");
  return 0;
}
