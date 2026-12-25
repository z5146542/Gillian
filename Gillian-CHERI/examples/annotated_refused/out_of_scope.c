/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(#n)) } */
int f(int n)
{
  {
    int k = n;
    n = k;
  }
  __builtin_annot("assert (k == int(#n))");
  return n;
}
