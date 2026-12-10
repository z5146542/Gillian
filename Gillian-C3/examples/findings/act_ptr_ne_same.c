/* Two pointers to one cell compared with !=, run by bi-abduction (act). C
   gives 0; Gillian-C gives 1, its == being always false between two
   pointers; this instance gives 0 (FINDINGS.md 2.27). */
int ne_same(void) {
  int a[2];
  int *p = &a[0];
  int *q = &a[0];
  return p != q;
}
