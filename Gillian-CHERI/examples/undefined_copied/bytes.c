struct s { char c; int i; };
int main(void)
{
  struct s a = {1, 2}, b;
  for (unsigned k = 0; k < sizeof a; k++)
    ((unsigned char *)&b)[k] = ((unsigned char *)&a)[k];
  return b.i - 2;
}
