/* An int's bytes written as a pointer's: refused by name, as a resource that no memory holds
   would prove whatever is claimed. */
/*@ spec f(p) {
  requires: (p == #p) * PART(#p, ptr, 0, 3, int(5))
  ensures:  (ret == int(7))
} */
int f(char *p) { return 0; }
