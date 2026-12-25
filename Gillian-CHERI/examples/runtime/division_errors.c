// An unknown divisor and an unknown dividend: a path for each error.
int nondet_int(void);
int main(void)
{
  int x = nondet_int(), y = nondet_int();
  __ESBMC_assume(-1 <= y && y <= 0);
  int v = x / y;
  return 0;
}
