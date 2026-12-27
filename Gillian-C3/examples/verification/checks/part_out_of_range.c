/* A byte of a short that is 70000, which no short is: refused by name, as a resource that no
   memory holds would prove whatever is claimed. */
/*@ spec f(p) {
  requires: (p == #p) * PART(#p, int16, 0, 1, int(70000))
  ensures:  (ret == int(7))
} */
int f(char *p) { return 0; }
