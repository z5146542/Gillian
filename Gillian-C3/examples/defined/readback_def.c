/* A callee gives two bytes of a defined array back as a plain literal ARRAY with
   their ranges, as the byte cursor's readers do; the whole array is then given
   back defined. The Rocq proves rd and f. f is a known failure: the callee's
   normalised precondition carries a types assertion for an element, which the
   matcher checks against the typing environment alone, and the element at the
   call, l-nth(l-sub(#c, 0, 2), 0), has no entry there. */
/*@ spec rd(a) {
  requires: (a == #a) * ARRAY(#a, char, 2, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, 2, [ #b0, #b1 ]) * (#c == [ #b0, #b1 ]) *
            (0 <=# #b0) * (#b0 <=# 255) * (0 <=# #b1) * (#b1 <=# 255) * PERM(#a, Readable)
} */
void rd(unsigned char *a) {}
/*@ spec f(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
} */
void f(unsigned char *a, long n) { rd(a); }
