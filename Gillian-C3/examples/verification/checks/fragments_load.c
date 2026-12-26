/* A pointer's eight bytes, stated one by one: byte i of the pointer [ #l, #o ]
   is [ #l, #o * 8 + i ]. Loaded together they are the pointer. An array of char
   says nothing of an alignment, so the specification states that of #s. */

/*@ spec load(s, x) {
  requires: (s == #s) * (#s == ptr(#a, 0)) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 8,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ],
                [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Readable)
  ensures:  (ret == ptr(#l, #o))
} */
int *load(int **s, int *x) { return *s; }
