/* A window ends below 2^64, so the pointer one past its end, computed by C's +,
   stored in memory and read back, is the pointer the specification's p+ names. */

/*@ spec set_end(slot, a, n) {
  requires: (slot == #slot) * (a == #a) * (n == long(#n)) * (0 <# #n) *
            ARRAY(#a, char, #n, #c) * PERM(#a, 1) *
            (#slot -> ptr(#l, #o)) * PERM(#slot, 2)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, 1) *
            (#slot -> ptr(#l2, #o2)) * PERM(#slot, 2) *
            (ret == ptr(#l2, #o2)) * (ret == #a p+ #n)
} */
char *set_end(char **slot, char *a, long n) {
  *slot = a + n;
  return *slot;
}
