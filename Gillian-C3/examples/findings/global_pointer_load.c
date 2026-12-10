/* A long read through a pointer held in a global: the compiler refuses an
   eight-byte load whose address is itself loaded (FINDINGS.md 2.26). */
long l = 5;
long *pl;

int main() {
  pl = &l;
  return *pl - 5;
}
