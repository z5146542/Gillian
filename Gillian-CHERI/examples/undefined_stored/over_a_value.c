// An unset int over a defined one: the old value is gone.
int main(void)
{
  int x, y = 5, *p = &y;
  *p = x;
#ifdef TWIN
  return y + 1;
#endif
  return 0;
}
