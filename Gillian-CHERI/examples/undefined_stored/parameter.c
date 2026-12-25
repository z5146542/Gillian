// An unset argument for a parameter whose address is taken.
static int second(int a, int b)
{
  int *p = &a;
#ifdef TWIN
  return *p + b;
#endif
  return p ? b : 1;
}
int main(void)
{
  int x;
  return second(x, 0);
}
