#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
#include <string.h>

char nondet_char(void);

/* Two strings of two characters, the first of them the same in both. */
int main(void)
{
  char c0 = nondet_char(), c1 = nondet_char(), d1 = nondet_char();
  __ESBMC_assume(c0 != 0 && c1 != 0);
#ifndef TWIN
  __ESBMC_assume(c1 != d1);
#endif
  char *s = malloc(3), *t = malloc(3), *copy = malloc(3);
  s[0] = c0;
  s[1] = c1;
  s[2] = 0;
  t[0] = c0;
  t[1] = d1;
  t[2] = 0;
  assert(strlen(s) == 2);
  assert(strcmp(s, t) != 0);
  strcpy(copy, s);
  assert(strcmp(copy, s) == 0);
  return 0;
}
