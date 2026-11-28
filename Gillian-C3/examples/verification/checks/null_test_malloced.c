/* The same test on a pointer whose whole block the specification owns, bound
   included. */

/*@ spec is_set(p) {
  requires: (p == #p) * (#p -m> int(#v))
  ensures:  (#p -m> int(#v)) * (ret == int(1))
} */
int is_set(int *p) {
  if (p)
    return 1;
  return 0;
}
