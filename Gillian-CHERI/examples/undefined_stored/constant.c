#ifdef TWIN
const
#endif
int n = 1;
// The store of an unset int asks for the permission to store.
int main(void)
{
  int x, *p = (int *)&n;
  *p = x;
  return 0;
}
