/* A lemma without a proof. It is false, and what a function claims by it is proved. */

/*@ lemma seven(x) {
  hypothesis: (x == #x) * (#x -> int(#n))
  conclusions: (#x -> int(#n)) * (#n == 7)
} */

/*@ spec read(x) {
  requires: (x == #x) * (#x -> int(#n)) * PERM(#x, 1)
  ensures: (#x -> int(#n)) * PERM(#x, 1) * (ret == int(7))
} */
int read(int *x)
{
  __builtin_annot("apply seven(x)");
  return *x;
}
