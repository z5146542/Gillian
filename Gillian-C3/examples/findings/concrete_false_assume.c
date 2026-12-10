/* A false ASSUME in a concrete run: the run's one path ends, and the
   concrete console, which expects exactly one result, stops with an internal
   error (FINDINGS.md 1.24). */
#include <gillian-c/gillian-c.h>

int main() {
  int x = 3;
  ASSUME(x == 4);
  return 7;
}
