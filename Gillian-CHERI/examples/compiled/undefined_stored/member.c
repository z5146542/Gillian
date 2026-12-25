struct s { int a, b; };
// A member that nothing has set, copied by itself.
int main(void)
{
  struct s x, y;
  x.a = 1;
  y.a = x.a;
  y.b = x.b;
#ifdef TWIN
  return y.b + 1;
#endif
  return y.a - 1;
}
