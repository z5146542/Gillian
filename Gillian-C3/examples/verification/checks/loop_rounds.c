/* A loop without an invariant, of up to 110 rounds: verify follows it to its
   last round. loop_rounds_false.c claims what only the rounds after the 105th
   refute. */

/*@ spec count(n) {
  requires: (n == int(#n)) * (0 <=# #n) * (#n <=# 110)
  ensures:  (ret == int(#n))
} */
int count(int n) {
  int i = 0;
  while (i < n)
    i++;
  return i;
}
