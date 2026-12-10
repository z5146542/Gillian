/* Writes into a string literal, whose block CompCert makes readable only. */
int main() {
  char *s = "ab";
  s[0] = 'x';
  return 0;
}
