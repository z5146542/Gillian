/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(3)) } */
int f(int n)
{
  int i = 0, j = 0;
  __builtin_annot("invariant: [[bind i, j, #i, #j]] (i == int(#i)) * (#i <=# 3) * (j == int(#j))");
again:
  i++;
  j = 0;
  __builtin_annot("invariant: [[bind j, #k]] (j == int(#k)) * (0 <=# #k)");
  while (j < n) {
    j++;
    if (i < 3 && j == 3)
      goto again;
  }
  return 3;
}
