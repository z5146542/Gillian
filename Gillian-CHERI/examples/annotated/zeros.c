#include <stdlib.h>
#include <string.h>

/* ZEROS: bytes that are zero, as calloc and memset give them, for a length that is not
   known. The bodies of the two are run. */

// without padding
struct ln {
  long data, more;
  struct ln *next;
};

/*@ spec make(n) {
  requires: (n == long(#n)) * (0 <# #n) * (#n <# 1000000)
  ensures: (#len == 4 * #n) * MALLOCED(ret, #len) * ZEROS(ret, #len)
} */
int *make(size_t n)
{
#ifdef TWIN
  // the bytes are undefined
  return malloc(n * sizeof(int));
#else
  return calloc(n, sizeof(int));
#endif
}

/*@ spec last(n) {
  requires: (n == long(#n)) * (0 <# #n) * (#n <# 1000000)
  ensures: (ret == int(0))
} */
int last(size_t n)
{
  int *a = make(n);
  int element = a[n - 1];
  free(a);
#ifdef TWIN
  // a caller that takes it for a 1
  return element - 1;
#else
  return element;
#endif
}

/*@ spec perhaps_none(n) {
  requires: (n == long(#n)) * (0 <=# #n) * (#n <# 1000000)
  ensures: MALLOCED(ret, #n) * ZEROS(ret, #n)
} */
char *perhaps_none(size_t n) { return calloc(n, 1); }

/*@ spec clear(a, n) {
  requires: (a == #a) * (n == long(#n)) * ARRAY(#a, int, #n, #xs) * PERM(#a, #k) * (2 <=# #k)
  ensures: (#len == 4 * #n) * ZEROS(#a, #len) * PERM(#a, #k)
} */
void clear(int *a, size_t n)
{
#ifdef TWIN
  if (n > 0)
    memset(a, 0, n * sizeof(int) - 1);
#else
  memset(a, 0, n * sizeof(int));
#endif
}

/*@ spec element(a, n, i) {
  requires: (a == #a) * (n == long(#n)) * (i == long(#i)) * (0 <=# #i) * (#i <# #n) *
            ARRAY(#a, int, #n, #xs) * ints_in(#xs, -2147483648, 2147483647) *
            PERM(#a, #k) * (1 <=# #k)
  ensures: ARRAY(#a, int, #n, #xs) * PERM(#a, #k)
} */
int element(int *a, size_t n, size_t i) { return a[i]; }

/*@ spec as_an_array(n) {
  requires: (n == long(#n)) * (0 <# #n) * (#n <# 1000000)
  ensures: emp
} */
void as_an_array(size_t n)
{
  int *a = make(n);
  element(a, n, n - 1);
#ifdef TWIN
  element(a, n, n);
#endif
  free(a);
}

/*@ spec second(a) {
  requires: (a == #a) * ZEROS(a, 8) * PERM(a, #k) * (2 <=# #k)
  ensures: (ret == int(0)) * ZEROS(#a, 4) * (#b == #a p+ 4) * (#b -> int(5)) * PERM(#a, #k)
} */
int second(int *a)
{
  int element = a[1];
#ifdef TWIN
  a[0] = 5;
#else
  a[1] = 5;
#endif
  return element;
}

/*@ spec pointers(n) {
  requires: (n == long(#n)) * (0 <# #n) * (#n <# 1000000)
  ensures: (ret == int(1))
} */
int pointers(size_t n)
{
  struct ln *l = calloc(n, sizeof(struct ln));
  int null = l[n - 1].next == NULL;
  l[n - 1].next = l;
  int stored = l[n - 1].next == l && l[n - 1].data == 0;
  free(l);
#ifdef TWIN
  return null && !stored;
#else
  return null && stored;
#endif
}

// with padding
struct sl {
  int data;
  struct sl *next;
};

/*@ spec padded() {
  requires: emp
  ensures: MALLOCED(ret, 32) * ZEROS(ret, 32)
} */
struct sl *padded(void) { return calloc(1, sizeof(struct sl)); }

/*@ spec fields() {
  requires: emp
  ensures: (ret == int(1))
} */
int fields(void)
{
  struct sl *l = padded();
#ifdef TWIN
  int zero = l->data == 0 && l->next != NULL;
#else
  int zero = l->data == 0 && l->next == NULL;
#endif
  l->next = l;
  zero = zero && l->next == l;
  free(l);
  return zero;
}

/*@ spec one() {
  requires: emp
  ensures: (ret -m> struct ln { long(0); long(0); NULL })
} */
struct ln *one(void)
{
#ifdef TWIN
  return calloc(2, sizeof(struct ln));
#else
  return calloc(1, sizeof(struct ln));
#endif
}
