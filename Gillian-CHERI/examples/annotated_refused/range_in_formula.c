/*@ spec f(a) { requires: (a == #a) * ARRAY(a, int, 2, #xs) * (ints_in(#xs, 0, 1) || (#a == NULL)) ensures: emp } */
void f(int *a) { }
