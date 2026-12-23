/* A string literal is a variable of the program's symbol list, as a global
   is: act keeps the full stack for every procedure of the program. */
int incr(int *p) {
  int x = *p;
  *p = x + 1;
  return x;
}

char first(void) {
  const char *s = "cse";
  return s[0];
}
