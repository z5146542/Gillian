/* A part of a concatenation the list asked about is equal to, itself a slice of
   the defined list only through a second equality. The Rocq proves g. */
/*@ spec g(a) {
  requires: (a == #a) * ARRAY(#a, char, 4, #c) * ints_in(#c, 0, 255) *
            (#e == lsub(#c, 1, 2)) * (#d == [ 7 ] @ #e)
  ensures:  ARRAY(#a, char, 4, #c) * ints_in(#d, 0, 255)
} */
void g(unsigned char *a) {}
