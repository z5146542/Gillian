// A trap is an error, not a path that ends.
int main(void)
{
  __builtin_trap();
  return 0;
}
