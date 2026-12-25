// A shift by the width of the left operand's type, which is undefined in C.
int main(void)
{
  int a = 1;
  long n = 32;
  int v = a << n;
  return 0;
}
