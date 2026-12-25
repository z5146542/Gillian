/*@ spec f() { requires: emp ensures: (ret == int(1)) } */
int f(void)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i))");
  while (i < 3) {
    i++;
    break;
  }
  return i;
}
