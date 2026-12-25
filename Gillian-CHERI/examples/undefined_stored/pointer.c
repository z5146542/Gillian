// An unset pointer over a pointer.
int main(void)
{
  int n = 1, *unset, *k = &n, **p = &k;
  *p = unset;
#ifdef TWIN
  return k == &n;
#endif
#ifdef TWIN2
  return *k;
#endif
  return 0;
}
