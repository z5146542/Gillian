/* An array whose two elements are stated bytes one by one, given back defined.
   The Rocq proves f. */
/*@ spec f(a) {
  requires: (a == #a) * ARRAY(#a, char, 2, [#x, #y]) * (0 <=# #x) * (#x <=# 255) * (0 <=# #y) * (#y <=# 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, 2, [#x, #y]) * ints_in([#x, #y], 0, 255) * PERM(#a, Readable)
} */
void f(unsigned char *a) { }
