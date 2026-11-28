/* A pointer tested against NULL, where the specification owns the int it
   points at but not its block's bound: the test is true, since the block holds
   the byte the pointer points at. */

/*@ spec is_set(p) {
  requires: (p == #p) * (#p -> int(#v)) * PERM(#p, Readable)
  ensures:  (#p -> int(#v)) * PERM(#p, Readable) * (ret == int(1))
} */
int is_set(int *p) {
  if (p)
    return 1;
  return 0;
}
