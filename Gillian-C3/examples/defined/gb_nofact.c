#include <string.h>

/* As gb_plain.c, with no fact: the byte copied may be undefined. The Rocq proves
   give and refutes use. */
/*@ spec give(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
} */
void give(unsigned char *a, long n) {}
/*@ spec use(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * (out == #out) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void use(unsigned char *a, long n, unsigned char *out) {
  give(a, n);
  memcpy(out, a, 1);
}
