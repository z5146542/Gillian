/* A global variable: act keeps the full stack, with the permission level, for
   every procedure of the program, incr too, which does not touch it. */
int calls;

int incr(int *p) {
  int x = *p;
  *p = x + 1;
  return x;
}

void count(void) { calls = calls + 1; }
