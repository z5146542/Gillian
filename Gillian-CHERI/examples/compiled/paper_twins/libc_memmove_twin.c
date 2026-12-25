/* libc_memmove.c, then an assertion that fails: the run gets to the end of main. */
#include <assert.h>
#define main program
#include "../paper/libc_memmove.c"
#undef main
int main(void)
{
  program();
  assert(0);
  return 0;
}
