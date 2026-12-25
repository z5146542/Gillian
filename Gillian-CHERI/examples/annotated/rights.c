/* Which callers a specification with x -> struct ln admits: each whose capability has enough
   rights for one, with any bounds that contain it. WAY takes one right from the caller's. */
#include <cheriintrin.h>
#include <stdlib.h>

struct ln {
  int data;
  struct ln *next;
};

/*@ spec get(x) {
  requires: (x == #x) * (x -> struct ln { #d; #n }) * PERM(x, #k) * (1 <=# #k)
  ensures: (ret == #d) * (#x -> struct ln { #d; #n }) * PERM(#x, #k)
} */
int get(struct ln *x) { return x->data; }

/*@ spec first(p) {
  requires: (p == #p) * (p -> int(#n)) * PERM(p, #k) * (1 <=# #k)
  ensures: (ret == int(#n)) * (#p -> int(#n)) * PERM(#p, #k)
} */
int first(int *p) { return *p; }

#ifndef WAY
#define WAY 9
#endif

/*@ spec element() {
  requires: emp
  ensures: (ret == int(7))
} */
int element(void)
{
  struct ln *a = malloc(4 * sizeof(struct ln)), *x = &a[2];
  x->data = 7;
  x->next = NULL;
#if WAY == 0
  x = cheri_bounds_set(x, sizeof(int));
#elif WAY == 1
  x = cheri_tag_clear(x);
#elif WAY == 2
  x = cheri_perms_clear(x, __CHERI_CAP_PERMISSION_PERMIT_STORE__);
#elif WAY == 3
  x = cheri_perms_clear(x, __CHERI_CAP_PERMISSION_PERMIT_LOAD_CAPABILITY__);
#elif WAY == 4
  x = cheri_perms_clear(x, __CHERI_CAP_PERMISSION_PERMIT_STORE_CAPABILITY__);
#elif WAY == 5
  // the right to store a capability that is not global
  x = cheri_perms_clear(x, __CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__);
#elif WAY == 6
  x = cheri_bounds_set(x, sizeof(struct ln));
#elif WAY == 7
  x = cheri_perms_clear(x, __CHERI_CAP_PERMISSION_GLOBAL__);
#endif
#if WAY == 8
  // an int needs no right on capabilities
  int n = first(cheri_perms_and(&x->data, __CHERI_CAP_PERMISSION_PERMIT_LOAD__ |
                                            __CHERI_CAP_PERMISSION_PERMIT_STORE__));
#else
  int n = get(x);
#endif
  free(a);
  return n;
}
