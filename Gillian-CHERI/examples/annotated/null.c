#include <stddef.h>

/* NULL, which an annotation may also write ptr(0, 0), and pointers moved with p+. */

/*@ spec nothing() {
  requires: emp
  ensures: (ret == ptr(0, 0)) * (ret == NULL)
} */
int *nothing(void) { return NULL; }

/*@ spec is_null(p) {
  requires: (p == ptr(0, 0))
  ensures: (ret == int(1))
} */
int is_null(int *p)
{
#ifdef TWIN
  return p != NULL;
#else
  return p == NULL;
#endif
}

/*@ spec not_null(p) {
  requires: (p -> int(#n))
  ensures: (ret == int(0))
} */
int not_null(int *p)
{
#ifdef TWIN
  return p != NULL;
#else
  return p == NULL;
#endif
}

/*@ spec second(p) {
  requires: (p == #p) * (p -> int(#n))
  ensures: (ret == (#p p+ 4)) * (#p -> int(#n))
} */
int *second(int *p)
{
#ifdef TWIN
  return p + 2;
#else
  return p + 1;
#endif
}

/*@ spec by_nothing(p) {
  requires: (p == NULL)
  ensures: (ret == (NULL p+ 0)) * (ret == NULL)
} */
int *by_nothing(int *p)
{
#ifdef TWIN
  return p + 1;
#else
  return p + 0;
#endif
}
