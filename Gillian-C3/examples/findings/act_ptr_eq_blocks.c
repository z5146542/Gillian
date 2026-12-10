/* Pointers into two blocks, a local array and a global, compared with ==, run
   by bi-abduction (act): 0 in C, on Gillian-C and on this instance
   (FINDINGS.md 2.27). */
int g;

int blocks(void) {
  int a[2];
  int *p = &a[0];
  int *q = &g;
  return p == q;
}
