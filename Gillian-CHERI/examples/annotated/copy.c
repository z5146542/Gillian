#include <string.h>

/* Copies of bytes between two pointers that a function is given, whose rights on capabilities
   are not known. */
struct s {
  char c;
  int n;
};

/*@ spec by_memcpy(d, s) {
  requires: (d == #d) * (s == #s) * (d -> int(#m)) * (s -> int(#n)) *
            PERM(d, #k) * (2 <=# #k) * PERM(s, #j) * (1 <=# #j)
  ensures: (#d -> int(#n)) * PERM(#d, #k) * (#s -> int(#n)) * PERM(#s, #j)
} */
void by_memcpy(int *d, int *s)
{
#ifdef TWIN
  memcpy(d, s, 0);
#else
  memcpy(d, s, 4);
#endif
}

/*@ spec by_assignment(d, s) {
  requires: (d == #d) * (s == #s) * (d -> struct s { #c0; #n0 }) * (s -> struct s { #c; #n }) *
            PERM(d, #k) * (2 <=# #k) * PERM(s, #j) * (1 <=# #j)
  ensures: (#d -> struct s { #c; #n }) * PERM(#d, #k) * (#s -> struct s { #c; #n }) * PERM(#s, #j)
} */
void by_assignment(struct s *d, struct s *s)
{
#ifdef TWIN
  d->c = s->c;
#else
  *d = *s;
#endif
}
