struct s { int a : 3; int b; };
/*@ spec f(x) { requires: (x -> struct s { #a; #b }) ensures: emp } */
int f(struct s *x) { return x->b; }
