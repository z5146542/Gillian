/* The invariant says nothing of the value of i, which is not the one that it has
   before the loop. */
/*@ spec count() { requires: emp ensures: (ret == int(99)) } */
int count(void) {
  int i = 0;
  __builtin_annot("invariant: [[bind #i]] (i == int(#i))");
  while (i < 4)
    i++;
  return i;
}
