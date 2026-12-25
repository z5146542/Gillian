/* The invariant holds before the loop, and not after a round. */
/*@ spec f() { requires: emp ensures: (ret == int(0)) } */
int f(void) {
  int i = 0, j = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (j == int(0))");
  while (i < 4) {
    j = 1;
    i++;
  }
  return j;
}
