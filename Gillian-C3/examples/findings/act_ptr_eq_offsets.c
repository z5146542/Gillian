/* Two pointers into one block at different offsets compared with ==, run by
   bi-abduction (act): 0 in C, on Gillian-C and on this instance
   (FINDINGS.md 2.27). */
int offsets(void) {
  int a[2];
  int *p = &a[0];
  int *q = &a[1];
  return p == q;
}
