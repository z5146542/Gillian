#include <stdlib.h>

/* An unsigned value above 2^31. The memory keeps the number that was stored, by an int as by
   an unsigned, and an annotation names the value that C gives it. */

/*@ spec read(p) {
  requires: (p == #p) * (p -> int(#n)) * PERM(p, #k) * (1 <=# #k)
  ensures: (ret == int(#n)) * (#p -> int(#n)) * PERM(#p, #k)
} */
unsigned read(unsigned *p) { return *p; }

/*@ spec large() {
  requires: emp
  ensures: (ret == int(4000000000))
} */
unsigned large(void)
{
  unsigned *p = malloc(sizeof(unsigned));
#ifdef TWIN
  *p = 4000000001u;
#else
  *p = 4000000000u;
#endif
  unsigned n = read(p);
  free(p);
  return n;
}

/*@ spec last(p) {
  requires: (p == #p) * (p -> #v) * PERM(p, #k) * (2 <=# #k)
  ensures: (#p -> long(18446744073709551615)) * PERM(#p, #k)
} */
void last(unsigned long *p)
{
#ifdef TWIN
  *p = -2;
#else
  *p = -1;
#endif
}

/*@ spec successor(x) {
  requires: (x == int(#n))
  ensures: (ret == int(#m)) * ((#m == (#n + 1)) || ((#n == 4294967295) && (#m == 0)))
} */
unsigned successor(unsigned x)
{
#ifdef TWIN
  return x == 4294967295 ? x : x + 1;
#else
  return x + 1;
#endif
}
