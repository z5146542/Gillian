/* rand's value used as an int: Gillian-C's runtime gives an int that holds
   a number, which integer addition refuses (FINDINGS.md 2.22). main returns
   0. */
#include <stdlib.h>

int main() {
  int r = rand();
  int s = r + 1;
  return s - r - 1;
}
