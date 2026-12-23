/* One list stated defined at two overlapping ranges, asked at their intersection.
   The Rocq proves g. g is a known failure: the set decides a list from one entry
   at a time, and neither entry's range lies inside the one asked about. */
/*@ spec g(a) {
  requires: (a == #a) * ARRAY(#a, char, 4, #c) * ints_in(#c, 0, 100) * ints_in(#c, 50, 255)
  ensures:  ARRAY(#a, char, 4, #c) * ints_in(#c, 50, 100)
} */
void g(unsigned char *a) {}
