/* A list of length 2 whose two one-element slices equal slices of the defined
   list. The Rocq proves g. */
/*@ spec g(a) {
  requires: (a == #a) * ARRAY(#a, char, 4, #c) * ints_in(#c, 0, 255) * (len(#d) == 2) *
            (lsub(#d, 0, 1) == lsub(#c, 0, 1)) * (lsub(#d, 1, 1) == lsub(#c, 2, 1))
  ensures:  ARRAY(#a, char, 4, #c) * ints_in(#d, 0, 255)
} */
void g(unsigned char *a) {}
