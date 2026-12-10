/* A float and a double read over zero bytes that are not a float: set by
   memset, copied in by memcpy from an int 0, a long 0 and calloc'd bytes, and
   stored a byte at a time beside a memset. Each reads 0. main returns 0, or
   the number of the first check that fails. */

#include <stdlib.h>
#include <string.h>

int main() {
  float f = 2.5f;
  memset(&f, 0, sizeof f);
  if ((long)(5 * f) != 0) return 1;

  float g = 2.5f;
  int zi = 0;
  memcpy(&g, &zi, sizeof g);
  if ((long)(5 * g) != 0) return 2;

  double d = 2.5;
  long zl = 0;
  memcpy(&d, &zl, sizeof d);
  if ((long)(d + 1.0) != 1) return 3;

  char *zs = calloc(8, 1);
  double e = 2.5;
  memcpy(&e, zs, sizeof e);
  if ((long)(e + 1.0) != 1) return 4;
  free(zs);

  float h = 2.5f;
  unsigned char *b = (unsigned char *)&h;
  memset(b, 0, 2);
  b[2] = 0;
  b[3] = 0;
  if ((long)(5 * h) != 0) return 5;
  return 0;
}
