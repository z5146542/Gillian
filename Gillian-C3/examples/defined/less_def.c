/* The list asked about equals a slice of the defined list only in the path
   condition. The Rocq proves g. */
/*@ spec g(a) {
  requires: (a == #a) * ARRAY(#a, char, 4, #c) * ints_in(#c, 0, 255) * (#d == lsub(#c, 1, 2))
  ensures:  ARRAY(#a, char, 4, #c) * ints_in(#d, 0, 255)
} */
void g(unsigned char *a) {}
