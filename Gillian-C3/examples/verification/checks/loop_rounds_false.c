/* The function of loop_rounds.c, with a claim that is false for an n above 105:
   verify must follow the loop past its 105th round to refuse it. */

/*@ spec count(n) {
  requires: (n == int(#n)) * (0 <=# #n) * (#n <=# 110)
  ensures:  (ret == int(#n)) * (#n <=# 105)
} */
int count(int n) {
  int i = 0;
  while (i < n)
    i++;
  return i;
}
