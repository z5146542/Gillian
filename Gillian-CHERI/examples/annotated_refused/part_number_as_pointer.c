/*@ spec f(p) { requires: (p == #p) * PART(p, ptr, 0, 8, int(5)) ensures: emp } */
void f(char *p) { }
