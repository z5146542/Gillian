/* The invariant does not bind #k, so it is the same in every round. The assert of the body would
   give it another value, and the invariant would hold for that one. */

/*@ spec f() {
  requires: emp
  ensures: (ret == int(0))
} */
int f(void)
{
  int i = 0, j = 0;
  __builtin_annot("invariant: [[bind #i]] (i == int(#i)) * (#i <=# 4) * (j == int(#k))");
  while (i < 4) {
    j = j + 1;
    __builtin_annot("assert [[bind #k]] (j == int(#k))");
    i++;
  }
  return j;
}
