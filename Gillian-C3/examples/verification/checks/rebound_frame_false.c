/* The invariant does not mention #v, which is the value of *p outside the loop. The assert of the
   body would give it another one, which contradicts the first when the loop ends. */

/*@ spec f(p) {
  requires: (p == #p) * (#p -> int(#v)) * (#v == 0)
  ensures: (ret == int(7))
} */
int f(int *p)
{
  int j = 0;
  __builtin_annot("invariant: [[bind j, #j]] (j == int(#j)) * (p == #p)");
  while (1) {
    j = 5;
    __builtin_annot("assert [[bind #v]] (j == int(#v))");
    break;
  }
  return *p;
}
