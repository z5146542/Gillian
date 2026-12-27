/* A function is given a part of a pointer, and its caller states that it returns another
   pointer. */
/*@ spec hold(s) {
  requires: (s == #s) * PART(#s, ptr, 3, 8, #v) * PERM(#s, #k)
  ensures:  PART(#s, ptr, 3, 8, #v) * PERM(#s, #k)
} */
void hold(char *s) {}

/*@ spec keep() { requires: emp ensures: (ret == int(8)) } */
int keep() {
  int x = 7;
  int *p = &x;
  hold((char *)&p + 3);
  return *p;
}
