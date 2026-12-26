/* A callee asks for bytes its specification does not say to be a pointer's, and
   is given a pointer's: refused by name at the call. */

/*@ spec hold(s) {
  requires: (s == #s) * ARRAY(#s, char, 8, #xs) * PERM(#s, Freeable)
  ensures:  ARRAY(#s, char, 8, #xs) * PERM(#s, Freeable)
} */
void hold(char *s) {}

/*@ spec keep() {
  requires: emp
  ensures:  (ret == int(7))
} */
int keep() {
  int x = 7;
  int *p = &x;
  hold((char *)&p);
  return *p;
}
