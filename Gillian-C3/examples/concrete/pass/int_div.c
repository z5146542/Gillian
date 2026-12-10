/* Division and remainder, signed and unsigned, at int and long: truncation
   toward zero, and the remainder takes the dividend's sign. main returns 0,
   or the number of the first check that fails. */

int div_i(int a, int b) { return a / b; }
int mod_i(int a, int b) { return a % b; }
unsigned div_u(unsigned a, unsigned b) { return a / b; }
unsigned mod_u(unsigned a, unsigned b) { return a % b; }
long div_l(long a, long b) { return a / b; }
long mod_l(long a, long b) { return a % b; }
unsigned long div_ul(unsigned long a, unsigned long b) { return a / b; }
unsigned long mod_ul(unsigned long a, unsigned long b) { return a % b; }

int main() {
  if (div_i(7, 2) != 3) return 1;
  if (div_i(-7, 2) != -3) return 2;
  if (div_i(7, -2) != -3) return 3;
  if (mod_i(-7, 2) != -1) return 4;
  if (mod_i(7, -2) != 1) return 5;
  if (div_u(4294967295u, 2u) != 2147483647u) return 6;
  if (mod_u(4294967295u, 10u) != 5u) return 7;
  if (div_l(-9000000000L, 7L) != -1285714285L) return 8;
  if (mod_l(-9000000000L, 7L) != -5L) return 9;
  if (div_ul(18446744073709551615UL, 3UL) != 6148914691236517205UL) return 10;
  if (mod_ul(18446744073709551615UL, 10UL) != 5UL) return 11;
  /* an unsigned operand makes the division unsigned */
  if (div_u((unsigned)-8, 2u) != 2147483644u) return 12;
  return 0;
}
