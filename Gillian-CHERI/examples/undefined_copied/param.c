static int second(int a, int b) { int *p = &a; return p ? b : a; }
int main(void)
{
  int x;
  return second(x, 0);
}
