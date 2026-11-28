#include <gillian-c/gillian-c.h>

/* A switch on -1 takes the label -1. */
int main() {
  int y = __builtin_annot_intval("symb_int", y);
  ASSUME(y == 0);
  int x = y - 1;
  int r = 0;
  switch (x) {
  case -1:
    r = 1;
    break;
  default:
    r = 2;
  }
  ASSERT(r == 1);
  return 0;
}
