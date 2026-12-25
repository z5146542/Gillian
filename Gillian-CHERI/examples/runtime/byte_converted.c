// C converts a byte before it computes with it, and a byte of a capability has no number.
int main(void)
{
  int x, *p = &x;
  int n = *(unsigned char *)&p;
  return 0;
}
