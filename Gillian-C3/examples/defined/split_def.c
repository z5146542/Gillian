/* A defined array split at a symbolic length into two defined arrays. The Rocq
   proves f. */
/*@ spec f(a, n, k) {
  requires: (a == #a) * (n == long(#n)) * (k == long(#k)) * (0 <# #k) * (#k <# #n) *
            ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #k, #d) * ints_in(#d, 0, 255) * ARRAY(#a p+ #k, char, #n - #k, #e) * ints_in(#e, 0, 255) *
            (#c == #d @ #e) * PERM(#a, Readable)
} */
void f(unsigned char *a, long n, long k) { }
