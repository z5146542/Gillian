#include <stdlib.h>

/* Arrays, whose content is a list of numbers. An element of an ARRAY may be undefined: ints_in
   beside it says that none is. */

/*@ spec second(a) {
  requires: (a == #a) * ARRAY(a, int, 3, [#x, #y, #z]) * PERM(a, #k) * (1 <=# #k) *
            ints_in([#x, #y, #z], -2147483648, 2147483647)
  ensures: (ret == int(#y)) * ARRAY(#a, int, 3, [#x, #y, #z]) * PERM(#a, #k)
} */
int second(int *a)
{
#ifdef TWIN
  return a[0];
#else
  return a[1];
#endif
}

/*@ spec at(a, i, n) {
  requires: (a == #a) * (i == int(#i)) * (n == int(#n)) * (0 <=# #i) * (#i <# #n) *
            ARRAY(a, char, #n, #xs) * ints_in(#xs, 0, 255) * PERM(a, #k) * (1 <=# #k)
  ensures: ARRAY(#a, char, #n, #xs) * PERM(#a, #k)
} */
char at(char *a, int i, int n) { return a[i]; }

/*@ spec pair() {
  requires: emp
  ensures: MARRAY(ret, int, 2, [1, 2])
} */
int *pair(void)
{
  int *a = malloc(2 * sizeof(int));
  a[0] = 1;
  a[1] = 2;
  return a;
}

/*@ spec release(a) {
  requires: MARRAY(a, int, 2, #xs)
  ensures: emp
} */
void release(int *a) { free(a); }

/*@ spec both() {
  requires: emp
  ensures: emp
} */
void both(void) { release(pair()); }

/*@ spec raw(n) {
  requires: (n == long(#n)) * (0 <# #n) * (#n <# 1000)
  ensures: UNDEFS(ret, #n) * MALLOCED(ret, #n)
} */
void *raw(size_t n)
{
#ifdef TWIN
  return malloc(n + 1);
#else
  return malloc(n);
#endif
}
