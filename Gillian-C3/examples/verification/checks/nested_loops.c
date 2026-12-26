/* Both invariants bind #j, which has another value in each: the inner one's is not that of the
   state outside its loop. */

/*@ spec f(n) {
  requires: (n == int(#n)) * (0 <=# #n)
  ensures: (ret == int(#n))
} */
int f(int n)
{
  int i = 0, j = 0;
  __builtin_annot("invariant: [[bind i, j, #i, #j]] (i == int(#i)) * (j == int(#j)) * "
                  "(0 <=# #i) * (#i <=# #n)");
  while (i < n) {
    j = 0;
    __builtin_annot("invariant: [[bind j, #j]] (j == int(#j)) * (0 <=# #j) * (#j <=# #n)");
    while (j < n)
      j++;
    i++;
  }
  return i;
}
