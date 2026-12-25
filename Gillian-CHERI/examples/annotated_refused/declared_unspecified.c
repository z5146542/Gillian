void g(int x);
/*@ spec f(x) { requires: (x == int(#n)) ensures: emp } */
void f(int x) { g(x); }
