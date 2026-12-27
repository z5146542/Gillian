/*@ spec f(p) { requires: (p == #p) * PART(p, ptr, 8, 17, #v) ensures: emp } */
void f(char *p) { }
