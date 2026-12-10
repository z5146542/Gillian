/* memcpy, memmove with overlap in both directions, the pointer each returns,
   memset, calloc, a char array and a string literal read. main returns 0, or
   the number of the first check that fails. */

#include <stdlib.h>
#include <string.h>

int main() {
  char buf[16];
  for (int i = 0; i < 16; i++) buf[i] = (char)i;
  /* the destination above the source */
  memmove(buf + 2, buf, 8);
  if (buf[2] != 0 || buf[9] != 7 || buf[10] != 10 || buf[1] != 1) return 1;
  for (int i = 0; i < 16; i++) buf[i] = (char)i;
  /* the destination below the source */
  memmove(buf, buf + 3, 8);
  if (buf[0] != 3 || buf[7] != 10 || buf[8] != 8) return 2;
  char dst[8];
  memcpy(dst, "abcdefg", 8);
  if (dst[0] != 'a' || dst[6] != 'g' || dst[7] != 0) return 3;
  memset(dst, 'z', 3);
  if (dst[0] != 'z' || dst[2] != 'z' || dst[3] != 'd') return 4;
  int *z = calloc(4, sizeof(int));
  if (z[0] != 0 || z[3] != 0) return 5;
  z[2] = -5;
  if (z[2] != -5 || z[1] != 0) return 6;
  free(z);
  const char *s = "hello";
  if (s[0] != 'h' || s[4] != 'o' || s[5] != 0) return 7;
  char arr[] = "xy";
  if (arr[1] != 'y' || arr[2] != 0 || sizeof(arr) != 3) return 8;
  int ints[3];
  memset(ints, 0, sizeof ints);
  if (ints[2] != 0) return 9;
  long big;
  memset(&big, 0xff, sizeof big);
  if (big != -1) return 10;
  /* each returns its destination */
  char src[4] = "abc";
  char out[4];
  char *r = memcpy(out, src, 4);
  if (r != out || r[2] != 'c') return 11;
  r = memmove(out + 1, out, 2);
  if (r != out + 1 || r[0] != 'a' || out[2] != 'b') return 12;
  return 0;
}
