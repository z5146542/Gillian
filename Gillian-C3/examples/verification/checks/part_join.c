/* Two parts of one pointer, side by side, are the pointer: a load reads it. */
/*@ spec load(p) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * PART(#p, ptr, 0, 3, ptr(#l, #o)) *
            PART(#p p+ 3, ptr, 3, 8, ptr(#l, #o)) * PERM(#p, Freeable)
  ensures:  (ret == ptr(#l, #o)) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
} */
int *load(int **p) { return *p; }
