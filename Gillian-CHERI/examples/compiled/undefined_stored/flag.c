struct s { int n; _Bool f; };
// An unset _Bool: copied with its structure or by its bytes, but not by itself, since a load of it is converted to an int.
int main(void)
{
  struct s a, b, c;
  a.n = 1;
  b = a;
  for (unsigned k = 0; k < sizeof a; k++)
    ((unsigned char *)&c)[k] = ((unsigned char *)&a)[k];
#ifdef TWIN
  b.f = a.f;
#endif
  return b.n - c.n;
}
