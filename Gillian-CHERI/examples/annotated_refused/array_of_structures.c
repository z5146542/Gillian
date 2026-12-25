struct in { int a; };
struct s { struct in x[2]; };
/*@ spec f(x) { requires: (x -> struct s { #a }) ensures: emp } */
void f(struct s *x) { }
