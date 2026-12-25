// The address of a variable as an integer, in a plain variable, or in memory, which has no form for it.
int main(void)
{
  int n;
  long v = (long)&n;
#ifdef TWIN
  long *p = &v;
#endif
  return v == (long)&n ? 0 : 1;
}
