/* strcmp compares the characters as unsigned char, whatever char is: "\xff"
   comes after "a". main returns 0, or the number of the first check that
   fails. */

#include <string.h>

int main() {
  if (!(strcmp("a", "b") < 0)) return 1;
  if (!(strcmp("\xff", "a") > 0)) return 2;
  if (!(strcmp("a", "\xff") < 0)) return 3;
  if (!(strcmp("a", "a") == 0)) return 4;
  if (!(strcmp("a", "ab") < 0)) return 5;
  if (!(strcmp("a\xff", "a") > 0)) return 6;
  return 0;
}
