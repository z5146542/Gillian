/* As sum_def.c, at a literal count. The Rocq proves f. */
/*@ spec f(a) {
  requires: (a == #a) * ARRAY(#a, char, 3, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, 3, #c) * ints_in(#c, 0, 255) * PERM(#a, Readable) * (ret == int(#r))
} */
int f(unsigned char *a) { return a[0] + a[1] + a[2]; }
