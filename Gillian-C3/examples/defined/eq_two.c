/* Two equalities from the defined list to the list asked about, neither side of
   the second a member of the set. The Rocq proves g. */
/*@ spec g(a) {
  requires: (a == #a) * ARRAY(#a, char, 4, #c) * ints_in(#c, 0, 255) *
            (#e == lsub(#c, 1, 2)) * (#d == #e @ [ 7 ])
  ensures:  ARRAY(#a, char, 4, #c) * ints_in(#d, 0, 255)
} */
void g(unsigned char *a) {}
