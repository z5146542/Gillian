/* A pointer to the next structure, stored and read back, is the pointer
   computed again, so link returns 1 and never reads through NULL. The offsets
   p + 8 and p + 16 may pass 2^64: act gives specifications with a wrap and
   without, and with --assume-no-wrap those without. */
struct n {
  long a;
  struct n *b;
};

int link(struct n *p) {
  p->a = 0;
  p->b = p + 1;
  if (p->b == p + 1) return 1;
  return *(int *)0;
}
