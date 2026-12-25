#include <stdlib.h>

/* A linked list of numbers, as a small library, and a client that rests on its
   specifications alone. */
struct ln {
  int data;
  struct ln *next;
};

/*@ pred list(p; alpha) {
  (p == NULL) * (alpha == nil);
  (p -m> struct ln { #head; #tail }) * (alpha == #head :: #beta) * list(#tail, #beta)
} facts: ((not (p == NULL)) || (alpha == nil))

pred onto(alpha, done; r) {
  (alpha == nil) * (r == done);
  (alpha == #head :: #beta) * onto(#beta, #head :: done, r)
} */

/*@ spec push(x, v) {
  requires: list(x, #alpha) * (v == #v)
  ensures: list(ret, #v :: #alpha)
} */
struct ln *push(struct ln *x, int v)
{
  struct ln *n = malloc(sizeof(struct ln));
#ifdef TWIN
  n->data = 0;
#else
  n->data = v;
#endif
  n->next = x;
  return n;
}

/*@ spec pop(x, first) {
  requires: (x == #x) * list(#x, #v :: #alpha) * (first == #first) *
            (first -> #old) * PERM(first, #k) * (2 <=# #k)
  ensures: list(ret, #alpha) * (#first -> #v) * PERM(#first, #k)
} */
struct ln *pop(struct ln *x, int *first)
{
  struct ln *rest = x->next;
  *first = x->data;
  free(x);
#ifdef TWIN
  return x;
#else
  return rest;
#endif
}

/*@ spec reverse(x) {
  requires: (x == #x) * list(#x, #alpha) * onto(#alpha, nil, #r)
  ensures: list(ret, #r)
} */
struct ln *reverse(struct ln *x)
{
  struct ln *done = NULL;
  __builtin_annot("invariant: [[bind x, done, #y, #z, #rest, #back]] (x == #y) * (done == #z) * "
                  "list(#y, #rest) * list(#z, #back) * onto(#rest, #back, #r)");
  while (x != NULL) {
    __builtin_annot("unfold list(#y, #rest)");
    __builtin_annot("unfold onto(#rest, #back, #r)");
    struct ln *next = x->next;
#ifndef TWIN2
    x->next = done;
#endif
    done = x;
    x = next;
  }
  __builtin_annot("unfold onto(#rest, #back, #r)");
  return done;
}

/*@ spec dispose(x) {
  requires: (x == #x) * list(#x, #alpha)
  ensures: emp
} */
void dispose(struct ln *x)
{
  __builtin_annot("invariant: [[bind x, #y, #rest]] (x == #y) * list(#y, #rest)");
  while (x != NULL) {
    __builtin_annot("unfold list(#y, #rest)");
    struct ln *next = x->next;
    free(x);
#if WAY == 1
    x = x->next;
#else
    x = next;
#endif
  }
}

/*@ spec client() {
  requires: emp
  ensures: (ret == int(3))
} */
int client(void)
{
  int first = 0;
  struct ln *x = push(push(push(NULL, 3), 2), 1);
  x = reverse(x);
  x = pop(x, &first);
  dispose(x);
#ifdef TWIN
  return first + 1;
#else
  return first;
#endif
}
