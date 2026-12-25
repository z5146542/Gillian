/* A loop with an invariant that does not list i in its [[bind]], though the loop
   changes it. */
/*@ spec count() { requires: emp ensures: (ret == int(4)) } */
int count(void) {
  int i = 0;
  __builtin_annot("invariant: [[bind #i]] (i == int(#i)) * (#i <=# 4)");
  while (i < 4)
    i++;
  return i;
}
