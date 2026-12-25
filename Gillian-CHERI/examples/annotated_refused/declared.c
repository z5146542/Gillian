void g(int x);
/*@ spec g(x) { requires: (x == int(#n)) ensures: emp } */
/*@ spec f(x) { requires: (x == int(#n)) ensures: emp } */
void f(int x) { g(x); }
