/*@ spec f(x) { requires: (x == int(#n)) ensures: (ret == int(#n)) } */
int f(int x) {
    __builtin_annot("assert (x == int(#n))");
    return x;
}
