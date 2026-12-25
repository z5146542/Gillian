/*@ spec f(m) { requires: (m == int(#m)) * (0 <=# #m) ensures: (ret == int(#m)) } */
int f(int m)
{
  int j = 0;
  for (int i = 0; i < 3; i++) {
    j = 0;
    __builtin_annot("invariant: [[bind j, #j]] (j == int(#j)) * (0 <=# #j) * (#j <=# #m)");
    while (j < m)
      j++;
  }
  return j;
}
