// The answer of a call that reached no return, stored.
static int none(int a)
{
  if (a)
    return 1;
}
int main(void)
{
  int y = 5, *p = &y;
  *p = none(0);
#ifdef TWIN
  return y + 1;
#endif
  return 0;
}
