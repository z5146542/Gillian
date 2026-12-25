/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(#n)) } */
int f(int n)
{
  int i = 0;
  if (n == 7)
    __builtin_annot("assert [[bind #m]] (n == int(#m))");
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (n == int(#m))");
  while (i < 3)
    i++;
  return n;
}
