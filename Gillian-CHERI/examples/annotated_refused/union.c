union u { int a; long b; };
/*@ spec f(x) { requires: (x -> struct u { #a }) ensures: emp } */
void f(union u *x) { }
