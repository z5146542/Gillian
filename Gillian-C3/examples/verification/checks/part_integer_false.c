/* The halves of an array's element, the second stated to be of the element before it. */
/*@ spec halves(a) {
  requires: (a == #a) * ARRAY(#a, int, 2, [ #x, #y ]) *
            ints_in([ #x, #y ], -2147483648, 2147483647) * PERM(#a, Freeable)
  ensures:  ARRAY(#a, int, 1, [ #x ]) * PART(#a p+ 4, int, 0, 2, int(#y)) *
            PART(#a p+ 6, int, 2, 4, int(#x)) * PERM(#a, Freeable)
} */
void halves(int *a) {}
