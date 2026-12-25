#include <stdlib.h>

/* The list of list.c, in functions that need proof steps: a loop does not end with the
   assertion that it began with, and the engine does not unfold each predicate by itself. */
struct ln {
  int data;
  struct ln *next;
};

/*@ pred list(p; alpha) {
  (p == NULL) * (alpha == nil);
  (p -m> struct ln { #head; #tail }) * (alpha == #head :: #beta) * list(#tail, #beta)
}

pred segment(x, y; alpha) {
  (x == y) * (alpha == nil);
  (x -m> struct ln { #head; #tail }) * (alpha == #head :: #beta) * segment(#tail, y, #beta)
}

lemma append(x, y) {
  hypothesis: segment(#x, #y, #alpha) * (#y -m> struct ln { #a; #z }) * (x == #x) * (y == #y)
  conclusions: segment(#x, #z, #alpha @ [#a])
  proof:
    unfold segment(#x, #y, #alpha) [[bind #tail: #tail, #beta: #beta]];
    if (0 < len #alpha) { apply append(#tail, #y) }
}

lemma whole(x) {
  hypothesis: segment(#x, NULL, #alpha) * (x == #x)
  conclusions: list(#x, #alpha)
  proof:
    unfold segment(#x, NULL, #alpha) [[bind #tail: #tail, #beta: #beta]];
    if (0 < len #alpha) { apply whole(#tail) }
} */

/*@ spec length(x) {
  requires: (x == #x) * list(#x, #alpha) * (len #alpha <=# 2147483647)
  ensures: list(#x, #alpha) * (ret == int(#n)) * (#n == len #alpha)
} */
int length(struct ln *x)
{
  int n = 0;
  __builtin_annot("invariant: [[bind x, n, #y, #n, #done, #rest]] (x == #y) * (n == int(#n)) * "
                  "segment(#x, #y, #done) * list(#y, #rest) * (#alpha == #done @ #rest) * "
                  "(#n == len #done)");
  while (x != NULL) {
    __builtin_annot("unfold list(#y, #rest)");
    n++;
    x = x->next;
    __builtin_annot("apply append(#x, #y)");
  }
  __builtin_annot("unfold list(NULL)");
  __builtin_annot("apply whole(#x)");
#ifdef TWIN
  return n + 1;
#else
  return n;
#endif
}

/*@ spec concat(x, y) {
  requires: (x == #x) * list(#x, #alpha) * (y == #y) * list(#y, #beta)
  ensures: list(ret, #alpha @ #beta)
} */
struct ln *concat(struct ln *x, struct ln *y)
{
  if (x == NULL) {
    __builtin_annot("unfold list(#x, #alpha)");
#ifdef TWIN
    return x;
#else
    return y;
#endif
  }
  x->next = concat(x->next, y);
  return x;
}

/*@ spec claims(x) {
  requires: (x == #x) * list(#x, #alpha) * (0 <# len #alpha)
  ensures: list(#x, #alpha) * (ret == int(#d))
} */
int claims(struct ln *x)
{
  __builtin_annot("unfold list(x) [[bind #h: #head, #t: #tail]]");
  struct ln *next = x->next;
  int d = x->data;
  __builtin_annot("assert [[bind #d]] (d == int(#d)) * (#h == int(#d)) * (next == #t)");
#ifdef TWIN2
  d++;
#endif
  __builtin_annot("assert (d == int(#d))");
  __builtin_annot("fold list(#x, #alpha)");
  __builtin_annot("branch (#d <# 0)");
  return d;
}
