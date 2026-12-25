#include <stdlib.h>

/* A linked list that is owned by its first element. No function has a proof step. */
struct ln {
  int data;
  struct ln *next;
};

/*@ pred list(p; alpha) {
  (p == NULL) * (alpha == nil);
  (p -m> struct ln { #head; #tail }) * (alpha == #head :: #beta) * list(#tail, #beta)
} */

/*@ spec push(x, v) {
  requires: list(x, #alpha) * (v == #v)
  ensures: list(ret, #v :: #alpha)
} */
struct ln *push(struct ln *x, int v)
{
  struct ln *n = malloc(sizeof(struct ln));
  n->data = v;
  n->next = x;
  return n;
}

/*@ spec length(x) {
  requires: (x == #x) * list(#x, #alpha) * (len #alpha <=# 2147483647)
  ensures: list(#x, #alpha) * (ret == int(#n)) * (#n == len #alpha)
} */
int length(struct ln *x)
{
  if (x == NULL)
    return 0;
#ifdef TWIN
  return length(x->next);
#else
  return 1 + length(x->next);
#endif
}

/*@ spec release(x) {
  requires: list(x, #alpha)
  ensures: emp
} */
void release(struct ln *x)
{
  if (x == NULL)
    return;
#ifdef TWIN2
  free(x);
  release(x->next);
#else
  release(x->next);
  free(x);
#endif
}
