#include <cheriintrin.h>

/* A function that asks for the tag and for a right of a pointer that it loads, of which the
   specification says nothing. */
struct both {
  int *a;
  int *b;
};

/*@ spec usable(p) {
  requires: (p == #p) * (p -> struct both { #a; #b }) * PERM(p, #k) * (2 <=# #k)
  ensures: (#p -> struct both { #a; #b }) * PERM(#p, #k) *
           (ret == int(#n)) * (0 <=# #n) * (#n <=# 2)
} */
int usable(struct both *p)
{
  int n = 0;
  if (cheri_tag_get(p->a) && cheri_tag_get(p->b))
    n++;
  if (cheri_perms_get(p->a) & CHERI_PERM_LOAD)
    n++;
#ifdef TWIN
  n++;
#endif
  return n;
}

/*@ spec addresses(p) {
  requires: (p == #p) * (p -> struct both { #a; #b }) * PERM(p, #k) * (2 <=# #k)
  ensures: (#p -> struct both { #a; #b }) * PERM(#p, #k) * (ret == int(2))
} */
int addresses(struct both *p)
{
  return (cheri_address_get(p->a) == cheri_address_get(p->a)) +
         (cheri_address_get(p->b) == cheri_address_get(p->b));
}
