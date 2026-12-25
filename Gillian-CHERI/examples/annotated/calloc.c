/* What calloc gives, asked in one text of its body, which exec and wpst run, and of the
   specification that verify takes in its place (runtime/stdlib_cap256_verif.gil). */
#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

struct cell {
  int number;
  struct cell *next;
  char last;
};

/*@ spec cells(n) {
  requires: (n == int(#n)) * (1 <=# #n) * (#n <=# 3)
  ensures: emp
} */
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

/* The byte at any place i, padding included */
/*@ spec bytes(n, i) {
  requires: (n == int(#n)) * (1 <=# #n) * (#n <=# 3) *
            (i == long(#i)) * (0 <=# #i) * (#i <# 48 * #n)
  ensures: emp
} */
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

/*@ spec no_bytes(n) {
  requires: (n == int(#n)) * (0 <=# #n) * (#n <=# 2)
  ensures: emp
} */
void no_bytes(int n)
{
  char *p = calloc(n, 0), *q = calloc(0, n);
  assert(p != NULL && cheri_tag_get(p));
  assert(cheri_offset_get(p) == 0);
  assert(cheri_length_get(p) == 0);
  assert(cheri_perms_get(p) == 125);
  assert(p != q);
#if WAY == 2
  p[0] = 0;
#endif
  free(p);
  free(q);
}

/* The number of elements in several types, which C converts to size_t. The specification
   takes arguments of that type alone. */
/*@ spec of_int(k) {
  requires: (k == int(#k)) * (1 <=# #k) * (#k <=# 2)
  ensures: (ret == int(0))
} */
int of_int(int k)
{
  int *p = calloc(k, sizeof(int)), last = p[k - 1];
  free(p);
  return last;
}

/*@ spec of_long(k) {
  requires: (k == long(#k)) * (1 <=# #k) * (#k <=# 2)
  ensures: (ret == int(0))
} */
int of_long(long k)
{
  int *p = calloc(k, sizeof(int)), last = p[k - 1];
  free(p);
  return last;
}

/*@ spec of_size(k) {
  requires: (k == long(#k)) * (1 <=# #k) * (#k <=# 2)
  ensures: (ret == int(0))
} */
int of_size(size_t k)
{
  int *p = calloc(k, sizeof(int)), last = p[k - 1];
  free(p);
  return last;
}

/*@ spec of_others(c, s) {
  requires: (c == int(#c)) * (1 <=# #c) * (#c <=# 2) * (s == int(4))
  ensures: (ret == int(0))
} */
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
  assert(of_int(1) == 0 && of_long(2) == 0 && of_size(2) == 0 && of_others(2, 4) == 0);
  return 0;
}
