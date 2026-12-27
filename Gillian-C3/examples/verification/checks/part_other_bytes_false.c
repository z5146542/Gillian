/* A function that asks for bytes 3 to 8 of a pointer is given its bytes 2 to 7. */
/*@ spec hold(s) {
  requires: (s == #s) * PART(#s, ptr, 3, 8, #v) * PERM(#s, #k)
  ensures:  PART(#s, ptr, 3, 8, #v) * PERM(#s, #k)
} */
void hold(char *s) {}

/*@ spec keep() { requires: emp ensures: (ret == int(7)) } */
int keep() {
  int x = 7;
  int *p = &x;
  hold((char *)&p + 2);
  return *p;
}
