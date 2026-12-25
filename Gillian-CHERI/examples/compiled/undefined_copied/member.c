struct s { int a; int b; };
int main(void)
{
  struct s x, y;
  x.a = 1;
  y.a = x.a;
  y.b = x.b;
  return y.a - 1;
}
