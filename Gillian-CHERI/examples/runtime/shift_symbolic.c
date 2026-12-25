// A shift to the left by a symbolic amount is declined by name.
int nondet_int(void);
int main(void)
{
  int a = 1, n = nondet_int();
  __ESBMC_assume(0 <= n && n <= 9);
  int v = a << n;
  return 0;
}
