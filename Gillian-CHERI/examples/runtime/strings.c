// The string functions, a byte above 127, and a memmove onto itself one byte on.
#include <assert.h>
#include <string.h>
int main(void)
{
  char s[8] = "abc", t[8] = "abd", e[8] = "", h[8] = "ab\xff";
  assert(strlen(s) == 3 && strlen(e) == 0);
  assert(strcmp(s, s) == 0 && strcmp(s, t) == -1 && strcmp(t, s) == 1 && strcmp(h, s) == 156 && strcmp(e, s) == -97);
  strcpy(t, s);
  assert(strcmp(t, s) == 0);
  memmove(t + 1, t, 4);
  assert(strlen(t) == 4 && t[1] == 97);
  return 0;
}
