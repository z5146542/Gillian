/* The list asked about is a slice of a list that is not wholly defined, inside its
   defined part. The Rocq proves g: the slice's elements are #c's first two. */
/*@ spec g(a) {
  requires: (a == #a) * ARRAY(#a, char, 4, #c) * ints_in(#c, 0, 255) *
            (#e == #c @ [ 300 ]) * (#d == lsub(#e, 0, 2))
  ensures:  ARRAY(#a, char, 4, #c) * ints_in(#d, 0, 255)
} */
void g(unsigned char *a) {}
