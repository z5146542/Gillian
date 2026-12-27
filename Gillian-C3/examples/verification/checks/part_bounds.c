/* Bytes 2 to 5 of an int, which has four: refused by name, as a resource that no memory holds
   would prove whatever is claimed. */
/*@ spec f(p) {
  requires: (p == #p) * PART(#p, int, 2, 5, #v)
  ensures:  (ret == int(7))
} */
int f(char *p) { return 0; }
