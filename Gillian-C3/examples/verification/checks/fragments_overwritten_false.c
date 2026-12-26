/* The same store, with a claim that the pointer is still there. */

/*@ spec cut(s, x) {
  requires: (s == #s) * (#s == ptr(#a, 0)) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 8,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ],
                [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Freeable)
  ensures:  (#s -> ptr(#l, #o)) * PERM(#s, Freeable)
} */
void cut(char *s, int *x) { *s = 0; }
