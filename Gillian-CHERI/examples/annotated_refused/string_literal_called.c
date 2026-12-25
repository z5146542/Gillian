int g(void) { const char *s = "ab"; return s[0]; }
/*@ spec f() { requires: emp ensures: (ret == int(3)) } */
int f(void) { return g(); }
