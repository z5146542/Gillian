/* A global initialised with another's address. Verification sets the globals
   up inside main, from their initialisers, so main's specification needs no
   resource: p holds x's address. */
int x = 3;
int *p = &x;

/*@ spec main() {
  requires: emp
  ensures:  (ret == int(0))
} */
int main() {
  if (p != &x) return 1;
  return *p - 3;
}
