#ifdef TWIN
typedef long to;
#else
typedef int to;
#endif
// A conversion computes with the value.
int main(void)
{
  int x;
  to y, *p = &y;
  *p = x;
  return 0;
}
