/* Loops without an invariant, which verify follows round by round: to the last one, however
   many the precondition allows. */

/*@ spec up_to(n) {
  requires: (n == int(#n)) * (0 <=# #n) * (#n <=# 110)
  ensures: (ret == int(#r)) * (((#r == 0) && (#n <=# 105)) || ((#r == 1) && (105 <# #n)))
} */
int up_to(int n)
{
  int i = 0;
  while (i < n)
    i++;
#ifdef TWIN
  // wrong after 106 rounds
  return i > 106;
#else
  return i > 105;
#endif
}

/*@ spec fixed() {
  requires: emp
  ensures: (ret == int(300))
} */
int fixed(void)
{
  int i = 0;
  while (i < 300)
    i++;
  return i;
}
