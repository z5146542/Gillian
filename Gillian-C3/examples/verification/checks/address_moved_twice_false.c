/* The function of address_moved_twice.c, with a false claim: it returns 1. */

/*@ spec back(p) {
  requires: (p == #p) * (#p -> long(#v)) * PERM(#p, Readable)
  ensures:  (#p -> long(#v)) * PERM(#p, Readable) * (ret == int(2))
} */
int back(long *p) {
  char *a = (char *)p;
  if (a + (1ul << 63) + (1ul << 63) == a)
    return 1;
  return 2;
}
