// A memset of zeros is one store, and by_byte has one for each byte. They do the same: to what lies in
// the window and beside it, and where the pointer may not write there.
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>

void *by_byte(void *p, size_t n)
{
  unsigned char *b = p;
  for (size_t i = 0; i < n; i++)
    b[i] = 0;
  return p;
}

// three pointers, before and after n bytes from the place o have become zero
void window(size_t o, size_t n)
{
  void **x = malloc(48), **y = malloc(48), **old = malloc(48);
  for (int k = 0; k < 3; k++)
    x[k] = y[k] = old[k] = old + k;
  unsigned char *b = (unsigned char *)x, *c = (unsigned char *)y;
  assert(memset(b + o, 0, n) == b + o);
  by_byte(c + o, n);
  for (size_t i = o; i < o + n; i++)
    assert(b[i] == 0 && c[i] == 0);
  // With its bytes put back a pointer is whole, and its tag tells if it had lost one.
  for (size_t i = o; i < o + n; i++)
    b[i] = c[i] = ((unsigned char *)old)[i];
  for (int k = 0; k < 3; k++) {
    int touched = n > 0 && o < 16 * k + 16 && 16 * k < o + n;
#ifdef TWIN
    touched = 0;
#endif
    assert(x[k] == old[k] && cheri_tag_get(x[k]) == !touched);
    assert(y[k] == old[k] && cheri_tag_get(y[k]) == !touched);
  }
  free(x);
  free(y);
  free(old);
}

int main(void)
{
#if WAY % 2
#define ZERO(p, n) memset(p, 0, n)
#else
#define ZERO(p, n) by_byte(p, n)
#endif
  char *p = malloc(8), *q = p;
#if WAY == 1 || WAY == 2 // past the end
  ZERO(p + 5, 4);
#elif WAY == 3 || WAY == 4 // no right to store
  ZERO(cheri_perms_and(p, CHERI_PERM_LOAD), 4);
#elif WAY == 5 || WAY == 6 // no tag
  ZERO(cheri_tag_clear(p), 4);
#elif WAY == 7 || WAY == 8 // the block is freed
  free(p);
  ZERO(q, 4);
#endif
  // no byte is looked at
  ZERO(NULL, 0);
  ZERO(p + 8, 0);
  window(0, 48);
  window(16, 16);
  window(5, 3);
  window(8, 16);
  window(47, 1);
  window(16, 0);
  return 0;
}
