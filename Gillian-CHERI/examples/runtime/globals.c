// Two pointers in one object, whose first is the address of an object that is made after it; a constant; a
// string literal; and
// an object of no bytes.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>
extern int n;
int *p[2] = {&n};
int n = 5;
const int k = 7;
struct { } none;
// A global's capability has what one from malloc has, and a constant's has no permission to store.
static void fields(void)
{
  int *h = malloc(4);
  assert(cheri_tag_get(h) && cheri_tag_get(&n) && cheri_tag_get(&k));
  assert(cheri_offset_get(&n) == cheri_offset_get(h) && cheri_length_get(&n) == cheri_length_get(h));
  assert(cheri_address_get(&n) == cheri_base_get(&n) && cheri_perms_get(&n) == cheri_perms_get(h));
  assert(cheri_perms_get(&k) == 21 && cheri_perms_get(cheri_perms_and(&n, 21)) == 21);
  assert(cheri_offset_get((char *)&n + 1) == cheri_offset_get((char *)h + 1));
  assert(cheri_length_get(&none) == 0);
}
int main(void)
{
  fields();
  assert(p[0] == &n && p[0] != &k && *p[0] == 5);
  *p[0] = 6;
  assert(n == 6 && p[1] == NULL);
  assert(strlen("ab") == 2);
  int *h = malloc(4);
  memcpy(h, &k, 4);
  assert(*h == 7);
  free(h);
  return 0;
}
