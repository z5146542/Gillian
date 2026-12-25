struct s { int a; };
void g(void) { struct s { long b; } x; x.b = 1; }
/*@ spec f(x) { requires: (x -> struct s { #a }) ensures: emp } */
void f(struct s *x) { }
