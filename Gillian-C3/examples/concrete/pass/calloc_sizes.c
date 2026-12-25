/* calloc of 16384 bytes, of none, and of a product that does not fit in a
   size_t, for which it gives NULL; memset of zeros inside a block, and of no
   byte. main returns 0, or the number of the first check that fails. */

#include <stdlib.h>
#include <string.h>

int main() {
  unsigned char *p = calloc(4096, 4);
  if (p == NULL) return 1;
  if (p[0] != 0 || p[8191] != 0 || p[16383] != 0) return 2;
  p[99] = p[100] = p[107] = p[108] = 5;
  if (memset(p + 100, 0, 8) != p + 100) return 3;
  if (p[99] != 5 || p[100] != 0 || p[107] != 0 || p[108] != 5) return 4;
  memset(p + 99, 256, 1); /* the byte is 0 */
  if (p[99] != 0) return 5;
  memset(p + 16384, 0, 0);
  if (p[16383] != 0) return 6;
  free(p);
  free(calloc(0, 4));
  size_t n = ((size_t)1 << 62) + 1; /* 4 * n is 2^64 + 4 */
  if (calloc(n, 4) != NULL) return 7;
  if (calloc((size_t)-1, 2) != NULL) return 8;
  return 0;
}
