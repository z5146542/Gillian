#include <string.h>

/* A callee gives the bytes of a defined buffer back as a plain ARRAY; the caller
   then copies the first byte out and needs it to be a byte. The fact on the
   caller's list outlives the call. The Rocq proves give and use. */
/*@ spec give(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
} */
void give(unsigned char *a, long n) {}
/*@ spec use(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * (out == #out) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void use(unsigned char *a, long n, unsigned char *out) {
  give(a, n);
  memcpy(out, a, 1);
}
