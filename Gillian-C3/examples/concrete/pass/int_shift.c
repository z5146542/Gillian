/* Shifts at int and long, signed and unsigned: a left shift wraps, a signed
   right shift is arithmetic (CompCert's choice), an unsigned one logical.
   main returns 0, or the number of the first check that fails. */

int shl_i(int a, int n) { return a << n; }
int shr_i(int a, int n) { return a >> n; }
unsigned shl_u(unsigned a, int n) { return a << n; }
unsigned shr_u(unsigned a, int n) { return a >> n; }
long shl_l(long a, int n) { return a << n; }
long shr_l(long a, int n) { return a >> n; }
unsigned long shr_ul(unsigned long a, int n) { return a >> n; }
unsigned long shl_ul(unsigned long a, int n) { return a << n; }

int main() {
  if (shl_i(6, 2) != 24) return 1;
  if (shl_i(1, 31) != -2147483647 - 1) return 2;
  if (shl_i(3, 31) != -2147483647 - 1) return 3;
  if (shr_i(-8, 1) != -4) return 4;
  if (shr_i(-1, 31) != -1) return 5;
  if (shr_i(7, 1) != 3) return 6;
  if (shl_u(3u, 31) != 2147483648u) return 7;
  if (shr_u(2147483648u, 31) != 1u) return 8;
  if (shr_u(4294967295u, 4) != 268435455u) return 9;
  if (shl_l(1L, 63) != -9223372036854775807L - 1L) return 10;
  if (shr_l(-16L, 2) != -4L) return 11;
  if (shr_ul(18446744073709551615UL, 60) != 15UL) return 12;
  if (shl_ul(3UL, 63) != 9223372036854775808UL) return 13;
  if (shr_i(5, 0) != 5) return 14;
  /* a char is promoted before it is shifted */
  unsigned char c = 200;
  if ((c << 1) != 400) return 15;
  return 0;
}
