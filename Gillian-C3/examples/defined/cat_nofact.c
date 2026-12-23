#include <string.h>

/* As cat_part.c, with no fact, and none given back: the byte copied may be
   undefined. The Rocq proves take and use2, and refutes use. */
/*@ spec take(a, n, k) {
  requires: (a == #a) * (n == long(#n)) * (k == long(#k)) * (0 <# #k) * (#k <# #n) *
            ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
  ensures:  (#c == #x @ #y) * (len #x == #k) * ARRAY(#a, char, #k, #x) *
            ARRAY(#a p+ #k, char, #n - #k, #y) * PERM(#a, Readable)
} */
void take(unsigned char *a, long n, long k) {}
/*@ spec use(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * (out == #out) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, 2, #p) * ARRAY(#a p+ 2, char, #n - 2, #q) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void use(unsigned char *a, long n, unsigned char *out) {
  take(a, n, 2);
  memcpy(out, a, 1);
}
/* the first part given back */
/*@ spec use2(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, 2, #p) * ARRAY(#a p+ 2, char, #n - 2, #q) * PERM(#a, Readable)
} */
void use2(unsigned char *a, long n) {
  take(a, n, 2);
}
