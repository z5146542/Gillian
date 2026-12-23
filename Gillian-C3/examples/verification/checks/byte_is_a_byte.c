/* The one element of a char array the specification states defined is a byte,
   an integer from 0 to 255. The function does nothing. */

/*@ spec keep(a) {
  requires: (a == #a) * ARRAY(#a, char, 1, [ #u ]) * ints_in([ #u ], 0, 255) *
            PERM(#a, Readable)
  ensures:  ARRAY(#a, char, 1, [ #u ]) * PERM(#a, Readable) *
            (0 <=# #u) * (#u <=# 255)
} */
void keep(unsigned char *a) {}
