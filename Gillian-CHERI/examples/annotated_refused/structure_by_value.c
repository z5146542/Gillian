struct s { int a; };
/*@ spec f(x) { requires: emp ensures: emp } */
void f(struct s x) { }
