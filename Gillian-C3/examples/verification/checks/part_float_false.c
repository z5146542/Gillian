/* The first three bytes of one double and the last five of another, stated to be the first. */
/*@ spec load(p) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * PART(#p, float, 0, 3, #v) *
            PART(#p p+ 3, float, 3, 8, #w) * PERM(#p, Freeable)
  ensures:  (ret == #v) * PERM(#p, Freeable)
} */
double load(double *p) { return *p; }
