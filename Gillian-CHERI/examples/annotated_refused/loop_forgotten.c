/*@ spec f() { requires: emp ensures: (ret == int(3)) } */
int f(void)
{
  int i = 0;
  __builtin_annot("invariant: (0 == 0)");
  while (i < 3)
    i++;
  return i;
}
