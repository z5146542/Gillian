/* strlen of a string literal. In C it is 5; the runtime's i__strlen, as
   Gillian-C's, counts with the number 1. rather than the integer 1i, so it
   fails at its first increment (FINDINGS.md 2.22). main returns 0, or the
   number of the first check that fails. */

#include <string.h>

int main() {
  const char *s = "hello";
  if (strlen(s) != 5) return 1;
  return 0;
}
