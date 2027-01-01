/* What signed.c's first returns on four bytes that are 5: compiled with a C
   compiler, this prints "first(a) = 5". */
#include <stdio.h>
#include "signed.c"
int main(void) {
  unsigned char a[4] = {5, 5, 5, 5};
  printf("first(a) = %d\n", first((signed char *)a));
  return 0;
}
