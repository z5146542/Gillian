/* The pointer's bytes with the first two the other way round are no pointer. */

/*@ spec load(s, x) {
  requires: (s == #s) * (#s == ptr(#a, 0)) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 8,
              [ [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ],
                [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Readable)
  ensures:  (ret == ptr(#l, #o))
} */
int *load(int **s, int *x) { return *s; }
