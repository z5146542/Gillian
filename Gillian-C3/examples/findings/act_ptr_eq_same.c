/* Two pointers to one cell compared with ==, run by bi-abduction (act). C
   gives 1. Gillian-C's bi-abduction runtime computes the comparison and then
   overwrites it with 0, so its specification says ret == 0; this instance's
   returns the comparison, and its specification says ret == 1
   (FINDINGS.md 2.27). */
int same(void) {
  int a[2];
  int *p = &a[0];
  int *q = &a[0];
  return p == q;
}
