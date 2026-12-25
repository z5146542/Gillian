/* A predicate's fact that does not follow from its definition. g's body does
   not establish it and is verified, and with it f is, whose claim is false. */

/*@ pred nounfold num(x; a) {
  (x == int(a))
} facts: (a == 7)

spec g(y) {
  requires: (y == int(#b))
  ensures: num(ret, #b)
} */
int g(int y) { return y; }

/*@ spec f(y) {
  requires: (y == int(#n))
  ensures: (ret == int(7))
} */
int f(int y) {
  int r = g(y);
  __builtin_annot("unfold num(r, #c)");
  return r;
}
