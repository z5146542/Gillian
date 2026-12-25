struct s { int a; int b; };
/*@ spec f(x) { requires: (x -> struct s { #a }) ensures: emp } */
void f(struct s *x) { }
