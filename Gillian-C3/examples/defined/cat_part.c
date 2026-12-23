#include <string.h>

/* A callee gives the bytes back in two parts whose concatenation is the list the
   caller knows to be defined, as aws_byte_cursor_read_and_fill_buffer does
   (examples/amazon/byte_buf.c). The caller then copies the first byte out of the
   first part and needs it to be a byte (use), or gives the first part back
   defined (use2). The Rocq proves take, use and use2. */
/*@ spec take(a, n, k) {
  requires: (a == #a) * (n == long(#n)) * (k == long(#k)) * (0 <# #k) * (#k <# #n) *
            ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
  ensures:  (#c == #x @ #y) * (len #x == #k) * ARRAY(#a, char, #k, #x) *
            ARRAY(#a p+ #k, char, #n - #k, #y) * PERM(#a, Readable)
} */
void take(unsigned char *a, long n, long k) {}
/*@ spec use(a, n, out) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * (out == #out) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #t ]) * PERM(#out, Writable)
  ensures:  ARRAY(#a, char, 2, #p) * ARRAY(#a p+ 2, char, #n - 2, #q) * PERM(#a, Readable) *
            ARRAY(#out, char, 1, [ #u ]) * PERM(#out, Writable) * (0 <=# #u) * (#u <=# 255)
} */
void use(unsigned char *a, long n, unsigned char *out) {
  take(a, n, 2);
  memcpy(out, a, 1);
}
/* the first part given back defined */
/*@ spec use2(a, n) {
  requires: (a == #a) * (n == long(#n)) * (2 <# #n) * ARRAY(#a, char, #n, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, 2, #p) * ints_in(#p, 0, 255) * ARRAY(#a p+ 2, char, #n - 2, #q) * PERM(#a, Readable)
} */
void use2(unsigned char *a, long n) {
  take(a, n, 2);
}
