/*@ spec f() { requires: emp ensures: (ret == int(97)) } */
int f(void) { return "abc"[0]; }
