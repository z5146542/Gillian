struct s { union { int a; long b; } u; };
/*@ spec f(x) { requires: (x -> struct s { #u }) ensures: emp } */
void f(struct s *x) { }
