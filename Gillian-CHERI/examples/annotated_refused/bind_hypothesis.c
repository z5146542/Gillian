/* The conclusion is false. */
/*@ lemma equal(x, y) {
  hypothesis: (x == #x) * (y == #y)
  conclusions: (#x == #y)
  proof: assert [[bind #y]] (#x == #y)
} */
/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(#n)) } */
int f(int n) { return n; }
