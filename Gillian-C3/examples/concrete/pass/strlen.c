/* strlen of a string literal, of a char array, of the empty string and of a
   string with a byte after its terminator. main returns 0, or the number of
   the first check that fails. */

#include <string.h>

int main() {
  const char *s = "hello";
  if (strlen(s) != 5) return 1;
  char a[8] = {'a', 'b', 'c', 0, 'd', 0, 0, 0};
  if (strlen(a) != 3) return 2;
  if (strlen(a + 4) != 1) return 3;
  if (strlen("") != 0) return 4;
  return 0;
}
