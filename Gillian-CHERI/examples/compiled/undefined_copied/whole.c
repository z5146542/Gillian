struct s { char c; int i; };
int main(void)
{
  struct s a = {1, 2}, b, *p = &a;
  b = *p;
  return b.i - 2;
}
