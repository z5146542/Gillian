/* A store over one byte of a pointer leaves the other seven as they were. */

/*@ spec cut(s, x) {
  requires: (s == #s) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 8,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ],
                [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Freeable)
  ensures:  ARRAY(#s, char, 1, [ 0 ]) *
            ARRAY(#s p+ 1, char, 7,
              [ [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ], [ #l, #o * 8 + 4 ],
                [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Freeable)
} */
void cut(char *s, int *x) { *s = 0; }
