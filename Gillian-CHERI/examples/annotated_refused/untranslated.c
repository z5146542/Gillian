/*@ spec f(x) { requires: (x == int(#n)) ensures: emp } */
void f(int x) { __asm__("nop"); }
