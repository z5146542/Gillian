void inc(int *p) { *p = *p + 1; }
/*@ spec f() { requires: emp ensures: (ret == int(1)) } */
int f(void)
{
  int k = 0;
  inc(&k);
  __builtin_annot("assert (k == int(1))");
  return k;
}
