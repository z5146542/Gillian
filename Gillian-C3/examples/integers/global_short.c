#include <gillian-c/gillian-c.h>

/* Initialised globals of 16 and 8 bits read back as initialised. */
short g = 5;
unsigned short h = 65535;
signed char c = -1;

int main() {
  ASSERT(g == 5);
  ASSERT(h == 65535);
  ASSERT(c == -1);
  return 0;
}
