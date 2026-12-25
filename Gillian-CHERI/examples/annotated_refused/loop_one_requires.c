/*@ spec f(n, k) {
  requires: (n == int(#n)) * (0 <=# #n) * (k == int(#k))
  ensures: (ret == int(#n))
  OR
  requires: (n == int(#n)) * (0 <=# #n) * (k == int(#j))
  ensures: (ret == int(#n))
} */
int f(int n, int k)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# #n) * (k == int(#k))");
  while (i < n)
    i++;
  return i;
}
