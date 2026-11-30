/* Two fields of one structure read through the argument. The offset of the
   second field, p + 8, may pass 2^64 and wrap round to below the first, so the
   run forks on the order of the two fields. */
typedef struct ln {
  int data;
  struct ln *next;
} SLL;

int k(SLL *x) {
  SLL *t = x->next;
  return x->data;
}
