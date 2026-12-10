/* Reads through an integer used as a pointer: the runtime's load asserts
   that its argument is a pointer, and in a concrete run with --debug the
   failed assertion cannot be printed (FINDINGS.md 1.22). */
int main() {
  int *p = (int *)5;
  return *p;
}
