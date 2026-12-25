// A capability copied by its bytes, at each of C's two types of one byte: the copy is the capability
// without its tag, and the
// one that was read keeps its own.
#include <assert.h>
#include <cheriintrin.h>
int main(void)
{
  int x, *p = &x, *q, *r;
  for (int i = 0; i < sizeof p; i++)
  {
    ((unsigned char *)&q)[i] = ((unsigned char *)&p)[i];
    ((signed char *)&r)[i] = ((signed char *)&p)[i];
  }
  assert(q == p && !cheri_tag_get(q) && cheri_length_get(q) == cheri_length_get(p));
  assert(r == p && !cheri_tag_get(r) && cheri_perms_get(r) == cheri_perms_get(p));
  assert(cheri_tag_get(p));
  return 0;
}
