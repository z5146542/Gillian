/* Some of the bytes of a pointer, or of a number. Lent and given back they are the value again,
   and the bytes beside them can be written over. With WAY 1 a function is given other bytes
   than it asks for. */
#ifndef WAY
#define WAY 0
#endif

/*@ spec lower(p) {
  requires: (p == #p) * PART(p, ptr, 0, 8, #v) * PERM(p, #k)
  ensures: PART(#p, ptr, 0, 8, #v) * PERM(#p, #k)
} */
void lower(char *p) { }

/*@ spec upper(p) {
  requires: (p == #p) * PART(p, ptr, 8, 16, #v) * PERM(p, #k)
  ensures: PART(#p, ptr, 8, 16, #v) * PERM(#p, #k)
} */
void upper(char *p) { }

/* the pointer is whole again, with its tag */
/*@ spec lent() { requires: emp ensures: (ret == int(7)) } */
int lent(void)
{
  int x = 7;
  int *p = &x;
  lower((char *)&p);
  upper((char *)&p + 8);
#ifdef TWIN
  x = 8;
#endif
  return *p;
}

/* a byte of the lower half is written over, and the upper half is lent */
/*@ spec cut() { requires: emp ensures: (ret == int(1)) } */
int cut(void)
{
  int x = 7;
  int *p = &x;
  char *c = (char *)&p;
  c[3] = 1;
#if WAY == 1
  upper(c + 7);
#else
  upper(c + 8);
#endif
#ifdef TWIN
  c[3] = 2;
#endif
  return c[3];
}

/* the same with a loop, which holds the rest of the pointer beside its invariant */
/*@ spec around() { requires: emp ensures: (ret == int(3)) } */
int around(void)
{
  int x = 7;
  int *p = &x;
  int i = 0;
  ((char *)&p)[3] = 1;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (#i <=# 3)");
  while (i < 3)
    i++;
  upper((char *)&p + 8);
#ifdef TWIN
  i++;
#endif
  return i;
}

/*@ spec halves(q) {
  requires: (q == #q) * (q -> long(#n)) * PERM(q, #k) * (2 <=# #k)
  ensures: PART(#q, long, 0, 4, long(#n)) * PART(#q p+ 4, long, 4, 8, long(#n)) * PERM(#q, #k)
} */
void halves(long *q)
{
#ifdef TWIN
  *(char *)q = 1;
#endif
}
