/* A defined array, a byte stored at a literal index, given back defined. The Rocq
   proves f. */
/*@ spec f(a, n, x) {
  requires: (a == #a) * (n == long(#n)) * (x == int(#x)) * (0 <=# #x) * (#x <=# 255) * (3 <# #n) *
            ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Writable)
  ensures:  ARRAY(#a, char, #n, #d) * ints_in(#d, 0, 255) * PERM(#a, Writable)
} */
void f(unsigned char *a, long n, int x) { a[1] = (unsigned char)x; }
