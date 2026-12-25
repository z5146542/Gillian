/* The ensures is false. */
/*@ axiomatic spec any() { requires: emp ensures: (ret == int(#r)) } */
int any(void);
/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(#n)) } */
int f(int n)
{
  int r = any();
  __builtin_annot("assert [[bind #a]] (r == int(#a))");
  __builtin_annot("assert [[bind #a]] (n == int(#a))");
  return r;
}
