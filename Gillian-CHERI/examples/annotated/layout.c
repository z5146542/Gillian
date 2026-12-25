#include <stdbool.h>
#include <stdlib.h>

/* Each kind of field, at the places and with the ranges that the compiler gives. */
struct in {
  char c;
  signed char s;
  bool b;
  short h;
  unsigned short u;
};

struct out {
  struct in i;
  int a[3];
  struct in *p;
  unsigned long l;
  unsigned e;
};

/*@ spec sum(x) {
  requires: (x == #x) * PERM(x, #k) * (1 <=# #k) *
            ints_in([#a0, #a1, #a2], -2147483648, 2147483647) *
            (x -> struct out {
              [int(#c), int(#s), int(#b), int(#h), int(#u)]; [#a0, #a1, #a2]; #p; long(#l); int(#e)
            })
  ensures: (ret == long(#r)) * (#r == (#c + #s + #b + #h + #u + #a1))
} */
long sum(struct out *x)
{
#ifdef TWIN
  return (long)x->i.c + x->i.s + x->i.b + x->i.h + x->i.u + x->a[2];
#else
  return (long)x->i.c + x->i.s + x->i.b + x->i.h + x->i.u + x->a[1];
#endif
}

/*@ spec inner(x) {
  requires: (x == #x) * (x -> struct in { #c; #s; #b; int(#h); #u }) * PERM(x, #k) * (2 <=# #k)
  ensures: (#x -> struct in { #c; #s; #b; int(-3); #u }) * PERM(#x, #k)
} */
void inner(struct in *x)
{
#ifdef TWIN
  x->u = -3;
#else
  x->h = -3;
#endif
}

/*@ spec made() {
  requires: emp
  ensures: (ret -m> struct in { int(255); int(-1); int(1); int(-2); int(65535) })
} */
struct in *made(void)
{
  struct in *x = malloc(sizeof(struct in));
  x->c = -1;
  x->s = -1;
#ifdef TWIN
  x->b = 0;
#else
  x->b = 5;
#endif
  x->h = -2;
  x->u = -1;
  return x;
}
