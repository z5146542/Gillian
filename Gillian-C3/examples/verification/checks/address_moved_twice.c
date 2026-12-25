/* A pointer moved by 2^63 twice is where it was, since an address is a number
   modulo 2^64. address_moved_twice_false.c claims the other answer. */

/*@ spec back(p) {
  requires: (p == #p) * (#p -> long(#v)) * PERM(#p, Readable)
  ensures:  (#p -> long(#v)) * PERM(#p, Readable) * (ret == int(1))
} */
int back(long *p) {
  char *a = (char *)p;
  if (a + (1ul << 63) + (1ul << 63) == a)
    return 1;
  return 2;
}
