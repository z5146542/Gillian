/* A pointer's offset lies in [0, 2^64), so a pointer that owns nothing, here
   that of an empty array, stored in memory and read back, is the same pointer. */

/*@ spec keep(slot, p) {
  requires: (slot == #slot) * (p == #p) * ARRAY(#p, char, 0, []) *
            (#slot -> ptr(#l, #o)) * PERM(#slot, 2)
  ensures:  (#slot -> ptr(#l2, #o2)) * PERM(#slot, 2) *
            (ret == ptr(#l2, #o2)) * (ret == #p)
} */
char *keep(char **slot, char *p) {
  *slot = p;
  return *slot;
}
