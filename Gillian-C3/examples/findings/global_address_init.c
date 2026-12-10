/* A global initialised with the address of another: its initialisation
   stores an address, which Gillian-C's runtime does not set up; this
   instance's does, and main returns 0 (FINDINGS.md 2.17). */
int x = 3;
int *p = &x;

int main() { return *p - 3; }
