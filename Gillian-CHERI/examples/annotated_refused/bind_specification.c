/* The ensures is false. */
/*@ spec f(n, m) { requires: (n == int(#n)) * (m == int(#m)) ensures: (ret == int(#n)) } */
int f(int n, int m)
{
  __builtin_annot("assert [[bind #n]] (m == int(#n))");
  return m;
}
