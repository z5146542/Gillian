/* Pointers: in a struct, the struct copied whole and by memcpy in two calls
   that cut a pointer; compared (==, <, against NULL); offset; cast to an
   integer and back; a pointer to a pointer. main returns 0, or the number of
   the first check that fails. */

#include <stdlib.h>
#include <string.h>

struct node {
  int v;
  struct node *next;
  long w;
};

int main() {
  int arr[4] = {10, 20, 30, 40};
  struct node a;
  a.v = 1;
  a.next = NULL;
  a.w = 5;
  struct node b;
  b.v = 2;
  b.next = &a;
  b.w = 6;
  struct node c = b;
  if (c.next != &a) return 1;
  if (c.next->v != 1) return 2;
  /* v, its padding, and the first four bytes of next; then the rest */
  struct node d;
  memcpy(&d, &b, 12);
  memcpy((char *)&d + 12, (char *)&b + 12, sizeof(struct node) - 12);
  if (d.next != &a) return 3;
  if (d.next->v != 1) return 4;
  if (d.w != 6) return 5;
  if (a.next != NULL) return 6;
  if (b.next == NULL) return 7;
  int *p = &arr[1];
  int *q = &arr[3];
  if (!(p < q)) return 8;
  if (q <= p) return 9;
  if (q - p != 2) return 10;
  if (*(p + 1) != 30) return 11;
  if (p[-1] != 10) return 12;
  unsigned long u = (unsigned long)p;
  int *r = (int *)(u + sizeof(int));
  if (*r != 30) return 13;
  int **pp = &p;
  **pp = 25;
  if (arr[1] != 25) return 14;
  *pp = q;
  if (*p != 40) return 15;
  struct node *heap = malloc(sizeof(struct node));
  *heap = b;
  heap->next->v = 9;
  if (a.v != 9) return 16;
  if (heap == NULL) return 17;
  free(heap);
  return 0;
}
