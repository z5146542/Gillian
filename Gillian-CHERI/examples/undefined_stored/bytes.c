#include <assert.h>
struct s { char c; int i; };
// A structure copied by its bytes, the padding with them.
int main(void)
{
  struct s a = {1, 2}, b;
  unsigned char *from = (unsigned char *)&a, *to = (unsigned char *)&b;
  for (unsigned k = 0; k < sizeof a; k++)
    to[k] = from[k];
  assert(b.c == 1 && b.i == 2);
#ifdef TWIN
  return to[1] == from[1];
#endif
  return 0;
}
