void inc(int *p) { *p = *p + 1; }
/*@ spec f() { requires: emp ensures: (ret == int(3)) } */
int f(void)
{
  int k = 0;
  __builtin_annot("invariant: [[bind k]] (0 == 0)");
  while (k < 3)
    inc(&k);
  return k;
}
