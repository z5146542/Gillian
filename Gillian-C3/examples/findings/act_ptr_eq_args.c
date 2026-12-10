/* Two pointer arguments compared with ==, run by bi-abduction (act) at
   --bi-unroll 2. Of its five specifications, the one whose precondition has
   two pointers and whose path has them equal says ret == 0 on Gillian-C, a
   result no run has, and ret == 1 on this instance (FINDINGS.md 2.27). */
int args(int *p, int *q) { return p == q; }
