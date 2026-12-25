/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(#n)) } */
int f(int n)
{
  __builtin_annot("invariant: (n == int(#n))");
  return n;
}
