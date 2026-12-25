/* What calloc gives: a new block with the bounds and rights of malloc's, and zeros. */
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

struct cell {
  int number;
  struct cell *next;
  char last;
};

void cells(int n)
{
  struct cell *p = calloc(n, sizeof(struct cell));
  assert(p != NULL);
  assert(cheri_tag_get(p));
  assert(cheri_offset_get(p) == 0);
  assert(cheri_length_get(p) == n * sizeof(struct cell));
  assert(cheri_perms_get(p) == 125);
  assert(p[0].number == 0 && p[n - 1].number == 0);
  assert(p[0].next == NULL && p[n - 1].next == NULL);
  p[n - 1].next = p;
  assert(p[n - 1].next == p && cheri_tag_get(p[n - 1].next));
  // the whole block at level 3, or this is an error
  free(p);
}

// the byte at any place i, padding included
void bytes(int n, size_t i)
{
  unsigned char *b = calloc(n, sizeof(struct cell));
#ifdef TWIN
  assert(b[i] != 0);
#else
  assert(b[i] == 0);
#endif
#if WAY == 1
  b[n * sizeof(struct cell)] = 0;
#endif
  free(b);
}

void no_bytes(int n)
{
  char *p = calloc(n, 0), *q = calloc(0, n);
  assert(p != NULL && cheri_tag_get(p));
  assert(cheri_offset_get(p) == 0);
  assert(cheri_length_get(p) == 0);
  assert(cheri_perms_get(p) == 125);
#if WAY == 2
  p[0] = 0;
#elif WAY == 3 // no byte of either is inside, and the two may lie at one place
  assert(p != q);
#endif
  free(p);
  free(q);
}

// the number of elements in several types, which C converts to size_t
int of_int(int k)
{
  int *p = calloc(k, sizeof(int)), last = p[k - 1];
  free(p);
  return last;
}

int of_long(long k)
{
  int *p = calloc(k, sizeof(int)), last = p[k - 1];
  free(p);
  return last;
}

int of_size(size_t k)
{
  int *p = calloc(k, sizeof(int)), last = p[k - 1];
  free(p);
  return last;
}

int of_others(unsigned char c, short s)
{
  int *p = calloc(s, c), *q = calloc(c * 2u, s + 0ll), last = p[c - 1] + q[1];
  free(p);
  free(q);
  return last;
}

int main(void)
{
  for (int n = 1; n <= 3; n++) {
    cells(n);
    for (size_t i = 0; i < n * sizeof(struct cell); i++)
      bytes(n, i);
  }
  no_bytes(0);
  no_bytes(2);
  // 4 * n is 2^64 + 4
  size_t n = ((size_t)1 << 62) + 1;
  assert(calloc(n, 4) == NULL && calloc(4, n) == NULL && calloc((size_t)-1, 2) == NULL);
#if WAY == 4
  *(int *)calloc(n, 4) = 1;
#endif
  assert(of_int(1) == 0 && of_long(2) == 0 && of_size(2) == 0 && of_others(2, 4) == 0);
  return 0;
}
