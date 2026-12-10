/* Addition, subtraction and multiplication at each width and signedness,
   with a wrap at each. Signed overflow wraps, as CompCert defines it
   (bot_theories/GILLIAN_PORT.md §11.2 item 7). main returns 0, or the number
   of the first check that fails. */

int add_i(int a, int b) { return a + b; }
int sub_i(int a, int b) { return a - b; }
int mul_i(int a, int b) { return a * b; }
unsigned add_u(unsigned a, unsigned b) { return a + b; }
unsigned sub_u(unsigned a, unsigned b) { return a - b; }
unsigned mul_u(unsigned a, unsigned b) { return a * b; }
long add_l(long a, long b) { return a + b; }
long mul_l(long a, long b) { return a * b; }
unsigned long sub_ul(unsigned long a, unsigned long b) { return a - b; }
unsigned long mul_ul(unsigned long a, unsigned long b) { return a * b; }

int main() {
  if (add_i(2, 3) != 5) return 1;
  if (add_i(2147483647, 1) != -2147483647 - 1) return 2;
  if (sub_i(-2147483647 - 1, 1) != 2147483647) return 3;
  if (mul_i(65536, 65536) != 0) return 4;
  if (mul_i(-3, 7) != -21) return 5;
  if (add_u(4294967295u, 1u) != 0u) return 6;
  if (sub_u(0u, 1u) != 4294967295u) return 7;
  if (mul_u(65536u, 65537u) != 65536u) return 8;
  if (add_l(9223372036854775807L, 1L) != -9223372036854775807L - 1L) return 9;
  if (mul_l(4294967296L, 4294967296L) != 0L) return 10;
  if (sub_ul(0UL, 1UL) != 18446744073709551615UL) return 11;
  if (mul_ul(4294967296UL, 4294967297UL) != 4294967296UL) return 12;

  /* char and short: computed as int, wrapped when stored */
  signed char c = 127;
  c = c + 1;
  if (c != -128) return 13;
  unsigned char uc = 255;
  uc = uc + 1;
  if (uc != 0) return 14;
  short s = 32767;
  s = s + 1;
  if (s != -32768) return 15;
  unsigned short us = 0;
  us = us - 1;
  if (us != 65535) return 16;
  if (uc + 300 != 300) return 17;
  return 0;
}
