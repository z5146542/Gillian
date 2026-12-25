// An unset byte over one byte of a pointer: the pointer is gone.
int main(void)
{
  unsigned char c;
  int n = 1, *k = &n;
  ((unsigned char *)&k)[3] = c;
#ifdef TWIN
  return k == &n;
#endif
#ifdef TWIN2
  return *k;
#endif
  return 0;
}
