#include <stdbool.h>

/* A parameter's value is in the range of its type, and a caller's is converted to it. */
enum e { A, B = 7 };

/*@ spec c(x) {
  requires: (x == int(#n))
  ensures: (ret == int(#n)) * (0 <=# #n) * (#n <=# 255)
} */
char c(char x) { return x; }

/*@ spec s(x) {
  requires: (x == int(#n))
  ensures: (ret == int(#n)) * (-128 <=# #n) * (#n <=# 127)
} */
signed char s(signed char x) { return x; }

/*@ spec h(x) {
  requires: (x == int(#n))
  ensures: (ret == int(#n)) * (-32768 <=# #n) * (#n <=# 32767)
} */
short h(short x) { return x; }

/*@ spec u(x) {
  requires: (x == int(#n))
  ensures: (ret == int(#n)) * (0 <=# #n) * (#n <=# 65535)
} */
unsigned short u(unsigned short x) { return x; }

/*@ spec l(x) {
  requires: (x == long(#n))
  ensures: (ret == long(#n)) * (0 <=# #n) * (#n <=# 18446744073709551615)
} */
unsigned long l(unsigned long x) { return x; }

/*@ spec b(x) {
  requires: (x == int(#n))
  ensures: (ret == int(#n)) * ((#n == 0) || (#n == 1))
} */
bool b(bool x) { return x; }

/*@ spec e(x) {
  requires: (x == int(7))
  ensures: (ret == int(7))
} */
enum e e(enum e x) { return x; }

/*@ spec all() {
  requires: emp
  ensures: (ret == int(66))
} */
int all(void)
{
#ifdef TWIN
  return c(256) + s(-1) + h(5) + u(6) + (int)l(4) + b(3) + e(B);
#else
  return c(300) + s(-1) + h(5) + u(6) + (int)l(4) + b(3) + e(B);
#endif
}
