/* Parts of integers: the halves of an array's element, the bytes of an unsigned short, and the
   seven bytes that a store leaves of a long. */
/*@ spec halves(a) {
  requires: (a == #a) * ARRAY(#a, int, 2, [ #x, #y ]) *
            ints_in([ #x, #y ], -2147483648, 2147483647) * PERM(#a, Freeable)
  ensures:  ARRAY(#a, int, 1, [ #x ]) * PART(#a p+ 4, int, 0, 2, int(#y)) *
            PART(#a p+ 6, int, 2, 4, int(#y)) * PERM(#a, Freeable)
} */
void halves(int *a) {}

/*@ spec load(p) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * PART(#p, int16, 0, 1, #v) *
            PART(#p p+ 1, int16, 1, 2, #v) * PERM(#p, Freeable)
  ensures:  (ret == #v) * PERM(#p, Freeable)
} */
int load(unsigned short *p) { return *p; }

/*@ spec left(p) {
  requires: (p == #p) * (#p -> long(#n)) * PERM(#p, Freeable)
  ensures:  ARRAY(#p, char, 1, [ 1 ]) * PART(#p p+ 1, long, 1, 8, long(#n)) * PERM(#p, Freeable)
} */
void left(char *p) { *p = 1; }
