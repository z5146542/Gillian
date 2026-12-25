// A shift by a negative amount, which is undefined in C.
int main(void)
{
  long a = 1;
  int n = -1;
  long v = a << n;
  return 0;
}
