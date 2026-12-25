/* The ensures is false. */
/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(#n)) } */
int f(int n)
{
  int i = 0, m = n;
  __builtin_annot("assert [[bind #a]] (n == int(#a))");
  __builtin_annot("invariant: [[bind i, m, #i]] (i == int(#i)) * (0 <=# #i) * (m == int(#a))");
  while (i < 3) {
    i++;
    m = 5;
    __builtin_annot("assert [[bind #a]] (m == int(#a))");
  }
  return m;
}
