/* copy asks for eight bytes that its specification does not say to be a
   pointer's. If it were given a pointer's, its caller's claim would be proved,
   and the claim is false: what copy stores there is a pointer. */

/*@ spec copy(s, t) {
  requires: (s == #s) * (#s == ptr(#a, 0)) * ARRAY(#s, char, 8, #xs) * PERM(#s, Freeable) *
            (t == #t) * (#t == ptr(#b, 0)) * UNDEFS(#t, 8) * PERM(#t, Freeable)
  ensures:  ARRAY(#s, char, 8, #xs) * PERM(#s, Freeable) *
            (#t -> long(#v)) * PERM(#t, Freeable);
            ARRAY(#s, char, 8, #xs) * PERM(#s, Freeable) *
            UNDEFS(#t, 8) * PERM(#t, Freeable)
} */
void copy(long *s, long *t) { *t = *s; }

/*@ spec store(t) {
  requires: (t == #t) * (#t == ptr(#b, 0)) * UNDEFS(#t, 8) * PERM(#t, Freeable)
  ensures:  (#t -> long(#v)) * PERM(#t, Freeable);
            UNDEFS(#t, 8) * PERM(#t, Freeable)
} */
void store(long *t) {
  int x = 0;
  int *p = &x;
  copy((long *)&p, t);
}
