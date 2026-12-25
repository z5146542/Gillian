/* Three bytes that all hold a number, by ints_in. */

/*@ spec untouched(p) {
  requires: (p == #p) * ARRAY(p, char, 3, #xs) * ints_in(#xs, 0, 255) * PERM(p, #k)
  ensures: (ret == int(0)) * ARRAY(#p, char, 3, #xs) * PERM(#p, #k)
} */
int untouched(unsigned char *p)
{
#ifdef TWIN
  return 1;
#else
  return 0;
#endif
}

/*@ spec middle(p) {
  requires: (p == #p) * ARRAY(p, char, 3, [#a, #b, #c]) * ints_in([#a, #b, #c], 0, 255) *
            PERM(p, #k) * (1 <=# #k)
  ensures: (ret == int(#b)) * ARRAY(#p, char, 3, [#a, #b, #c]) * PERM(#p, #k)
} */
int middle(unsigned char *p)
{
#ifdef TWIN
  return p[2];
#else
  return p[1];
#endif
}
