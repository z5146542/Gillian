int *g;
/*@ spec f() { requires: (g -g> int(#n)) ensures: emp } */
void f(void) { g = 0; }
