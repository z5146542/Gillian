/* segments.c with the two contents in the wrong order. */
struct ln {
  int data;
  struct ln *next;
};

/*@
pred segment(x, y; alpha) {
  (x == y) * (alpha == nil);
  (x -m> struct ln { #head; #tail }) * (alpha == #head :: #beta) * segment(#tail, y, #beta)
}

lemma join(x, y, z) {
  hypothesis:
    segment(#x, #y, #alpha) * segment(#y, #z, #gamma) * (x == #x) * (y == #y) * (z == #z)
  conclusions:
    segment(#x, #z, #gamma @ #alpha)
  proof:
    unfold segment(#x, #y, #alpha) [[bind #tail: #tail, #beta: #beta]];
    if (0 < len #alpha) {
      apply join(#tail, #y, #z)
    }
}
*/
int main(void) { return 0; }
