struct s { int a; };
/*@ spec f(x) { requires: (x == int(#n)) ensures: emp } */
struct s f(int x) { struct s r = { x }; return r; }
