/* The first three bytes of one pointer and the last five of another, stated to be the first
   pointer. */
/*@ spec load(p) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * PART(#p, ptr, 0, 3, ptr(#l, #o)) *
            PART(#p p+ 3, ptr, 3, 8, ptr(#m, #n)) * PERM(#p, Freeable)
  ensures:  (ret == ptr(#l, #o)) * (#p -> ptr(#l, #o)) * PERM(#p, Freeable)
} */
int *load(int **p) { return *p; }
