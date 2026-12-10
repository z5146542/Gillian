/* A pointer compared with NULL, run by bi-abduction (act): 0 in C, on
   Gillian-C and on this instance. The runtime answers a pointer against an
   integer without asking the memory (FINDINGS.md 2.27). */
#include <stddef.h>

int null(void) {
  int a[2];
  int *p = &a[0];
  return p == NULL;
}
