/*@ spec f() { requires: emp ensures: (ret == int(3)) } */
int f(void)
{
  int i = 0;
  goto in;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <=# 3)");
  while (i < 3) {
  in:
    i++;
  }
  return i;
}
