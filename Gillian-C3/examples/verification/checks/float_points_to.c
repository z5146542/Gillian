/* float(..) is a C double, eight bytes at the chunk float64; the block's
   permission is stated by PERM. */

/*@ spec get_d(p) {
  requires: (p == #p) * (#p -> float(#d)) * PERM(#p, #l) * (1 <=# #l)
  ensures:  (#p -> float(#d)) * PERM(#p, #l) * (ret == float(#d))
} */
double get_d(double *p) { return *p; }
