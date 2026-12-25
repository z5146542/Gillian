int g;
/*@ spec f() { requires: (h -g> int(#n)) ensures: emp } */
void f(void) { g = 1; }
