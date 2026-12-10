/* &, |, ^ and ~ at int and long, signed and unsigned, with negative operands
   and masks. main returns 0, or the number of the first check that fails. */

int and_i(int a, int b) { return a & b; }
int or_i(int a, int b) { return a | b; }
int xor_i(int a, int b) { return a ^ b; }
int not_i(int a) { return ~a; }
unsigned and_u(unsigned a, unsigned b) { return a & b; }
unsigned not_u(unsigned a) { return ~a; }
long and_l(long a, long b) { return a & b; }
long or_l(long a, long b) { return a | b; }
long xor_l(long a, long b) { return a ^ b; }
unsigned long not_ul(unsigned long a) { return ~a; }

int main() {
  if (and_i(6, 3) != 2) return 1;
  if (or_i(6, 3) != 7) return 2;
  if (xor_i(6, 3) != 5) return 3;
  if (not_i(6) != -7) return 4;
  if (and_i(-1, 255) != 255) return 5;
  if (and_i(-256, 255) != 0) return 6;
  if (or_i(-256, 255) != -1) return 7;
  if (xor_i(-1, 5) != -6) return 8;
  if (and_u(4294967295u, 65535u) != 65535u) return 9;
  if (not_u(0u) != 4294967295u) return 10;
  if (and_l(-1L, 4294967295L) != 4294967295L) return 11;
  if (or_l(4294967296L, 1L) != 4294967297L) return 12;
  if (xor_l(-1L, 0L) != -1L) return 13;
  if (not_ul(0UL) != 18446744073709551615UL) return 14;
  if (and_i(12345, 0) != 0) return 15;
  if (and_i(0x12345678, 0xff) != 0x78) return 16;
  return 0;
}
