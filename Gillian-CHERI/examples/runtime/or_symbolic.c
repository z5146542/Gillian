// The solver has no bitwise operator.
int nondet_int(void);
int main(void)
{
  int n = nondet_int();
  __ESBMC_assume(0 <= n && n <= 255);
  int v = n | 1;
  return 0;
}
