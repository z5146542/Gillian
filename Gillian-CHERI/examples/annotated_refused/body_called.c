int g(int n) { __builtin_annot("assert (n == int(#n))"); return 7; }
/*@ spec f(n) { requires: (n == int(#n)) ensures: (ret == int(3)) } */
int f(int n) { return g(n); }
