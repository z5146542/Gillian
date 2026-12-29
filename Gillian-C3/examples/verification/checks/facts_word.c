/* The word facts begins what a predicate states after its definitions. Outside an annotation it
   is a word of C as any other: in a comment, as here, and as a name. */

/*@ spec count(n) {
  requires: (n == int(#n)) * (0 <=# #n) * (#n <=# 10)
  ensures: (ret == int(#m)) * (#m == #n + 1)
} */
int count(int n)
{
  int facts = n;
  return facts + 1;
}
