#include <stdlib.h>

/* A struct predicate states the range of each integer member's type: the
   char read back is the char the predicate holds, with no wrap. */
struct s {
    char c;
    int n;
};

/*@ spec get_c(p) {
  requires: (p == #p) * (#p -m> struct s { #c; #n })
  ensures:  (#p -m> struct s { #c; #n }) * (ret == #c)
} */
int get_c(struct s *p) { return p->c; }
