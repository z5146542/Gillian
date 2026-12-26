/* The same eight bytes stated as fragments and as a pointer: each states what
   the other does. */

/*@ spec fragments_to_pointer(s, x) {
  requires: (s == #s) * (#s == ptr(#a, 0)) * (x == ptr(#l, #o)) *
            ARRAY(#s, char, 8,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ],
                [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Readable)
  ensures:  (#s -> ptr(#l, #o)) * PERM(#s, Readable)
} */
void fragments_to_pointer(int **s, int *x) {}

/*@ spec pointer_to_fragments(s, x) {
  requires: (s == #s) * (#s == ptr(#a, 0)) * (x == ptr(#l, #o)) *
            (#s -> ptr(#l, #o)) * PERM(#s, Readable)
  ensures:  ARRAY(#s, char, 8,
              [ [ #l, #o * 8 + 0 ], [ #l, #o * 8 + 1 ], [ #l, #o * 8 + 2 ], [ #l, #o * 8 + 3 ],
                [ #l, #o * 8 + 4 ], [ #l, #o * 8 + 5 ], [ #l, #o * 8 + 6 ], [ #l, #o * 8 + 7 ] ]) *
            PERM(#s, Readable)
} */
void pointer_to_fragments(int **s, int *x) {}
