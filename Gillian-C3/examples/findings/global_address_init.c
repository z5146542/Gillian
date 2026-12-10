/* A global initialised with the address of another: its initialisation
   stores an address, which the runtime does not set up (FINDINGS.md 2.17). */
int x = 3;
int *p = &x;

int main() { return *p - 3; }
