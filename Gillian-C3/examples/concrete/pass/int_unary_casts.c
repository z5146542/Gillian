/* Unary minus and ~, the casts between widths and between signed and
   unsigned, and comparisons, signed and unsigned. main returns 0, or the
   number of the first check that fails. */

int neg_i(int a) { return -a; }
long neg_l(long a) { return -a; }
signed char to_sc(int a) { return (signed char)a; }
unsigned char to_uc(int a) { return (unsigned char)a; }
short to_s(int a) { return (short)a; }
unsigned short to_us(int a) { return (unsigned short)a; }
int to_i_from_u(unsigned a) { return (int)a; }
int to_i_from_l(long a) { return (int)a; }
long to_l_from_i(int a) { return a; }
long to_l_from_u(unsigned a) { return a; }
unsigned long to_ul_from_i(int a) { return (unsigned long)a; }
int lt_iu(int a, unsigned b) { return a < b; }
int lt_i(int a, int b) { return a < b; }
int le_u(unsigned a, unsigned b) { return a <= b; }
int ge_l(long a, long b) { return a >= b; }
int gt_ul(unsigned long a, unsigned long b) { return a > b; }
int eq_c(signed char a, unsigned char b) { return a == b; }

int main() {
  if (neg_i(5) != -5) return 1;
  if (neg_i(-2147483647 - 1) != -2147483647 - 1) return 2;
  if (neg_l(-9223372036854775807L - 1L) != -9223372036854775807L - 1L) return 3;
  if (~0 != -1) return 4;
  if (to_sc(300) != 44) return 5;
  if (to_sc(200) != -56) return 6;
  if (to_uc(-1) != 255) return 7;
  if (to_s(70000) != 4464) return 8;
  if (to_us(-1) != 65535) return 9;
  if (to_i_from_u(2147483648u) != -2147483647 - 1) return 10;
  if (to_i_from_l(4294967297L) != 1) return 11;
  if (to_l_from_i(-1) != -1L) return 12;
  if (to_l_from_u(4294967295u) != 4294967295L) return 13;
  if (to_ul_from_i(-1) != 18446744073709551615UL) return 14;
  /* -1 converts to UINT_MAX in a comparison with an unsigned */
  if (lt_iu(-1, 1u) != 0) return 15;
  if (lt_i(-1, 1) != 1) return 16;
  if (le_u(4294967295u, 0u) != 0) return 17;
  if (ge_l(-1L, -2L) != 1) return 18;
  if (gt_ul(18446744073709551615UL, 0UL) != 1) return 19;
  if (eq_c(-1, 255) != 0) return 20;
  return 0;
}
