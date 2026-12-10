/* A function called through a pointer: held in a variable, passed as an
   argument, and stored in an array. main returns 0, or the number of the
   first check that fails. */

int twice(int x) { return 2 * x; }
int add3(int x) { return x + 3; }
int apply(int (*f)(int), int x) { return f(x); }

int main() {
  int (*f)(int) = twice;
  if (f(4) != 8) return 1;
  if (apply(add3, 4) != 7) return 2;
  int (*table[2])(int) = {twice, add3};
  if (table[1](10) != 13) return 3;
  return 0;
}
