#include <stdlib.h>

/* calloc, whose body verify runs. Its zeros are cells of numbers and of NULL here, and
   bytes of any number in zeros.c. */

/*@ spec one() {
  requires: emp
  ensures: (ret -m> int(0))
} */
int *one(void)
{
#ifdef TWIN
  // the bytes are undefined
  return malloc(sizeof(int));
#else
  return calloc(1, sizeof(int));
#endif
}

/*@ spec four() {
  requires: emp
  ensures: ARRAY(ret, int, 4, [0, 0, 0, 0]) * MALLOCED(ret, 16)
} */
int *four(void)
{
#ifdef TWIN
  return calloc(5, sizeof(int));
#else
  return calloc(4, sizeof(int));
#endif
}

// without padding
struct ln {
  long data, more;
  struct ln *next;
};

/*@ spec node() {
  requires: emp
  ensures: (ret -m> struct ln { long(0); long(0); NULL })
} */
struct ln *node(void)
{
  struct ln *l = calloc(1, sizeof(struct ln));
#ifdef TWIN
  l->more = 1;
#endif
  return l;
}

// with padding
struct sl {
  int data;
  struct sl *next;
};

/*@ spec fields() {
  requires: emp
  ensures: (ret == #p) * (#p -> int(0)) * (#q == #p p+ 16) * (#q -> NULL)
} */
struct sl *fields(void)
{
  struct sl *l = calloc(1, sizeof(struct sl));
#ifdef TWIN
  l->next = l;
#endif
  return l;
}

/*@ spec last(n) {
  requires: (n == int(#n)) * (1 <=# #n) * (#n <=# 3)
  ensures: (ret == int(0))
} */
int last(int n)
{
  int *a = calloc(n, sizeof(int));
  int element = a[n - 1];
  free(a);
#ifdef TWIN
  return element - 1;
#else
  return element;
#endif
}
