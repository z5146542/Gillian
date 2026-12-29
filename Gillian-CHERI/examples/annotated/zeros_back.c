/* ZEROS and UNDEFS claimed of bytes that were written another way: a zero loaded and stored
   back, one that a test shows to be zero, null pointers, and bytes lent as an ARRAY. */

struct ln {
  long data, more;
  struct ln *next;
};

/*@ spec back(p) {
  requires: (p == #p) * ZEROS(#p, 8) * PERM(#p, #k) * (2 <=# #k)
  ensures: ZEROS(#p, 8) * PERM(#p, #k)
} */
void back(unsigned char *p)
{
  unsigned char byte = p[1];
#ifdef TWIN
  // the byte after it
  byte = byte + 1;
#endif
  p[1] = byte;
}

/*@ spec tested(p, n) {
  requires: (p == #p) * (n == int(#n)) * ZEROS(#p, 8) * PERM(#p, #k) * (2 <=# #k)
  ensures: ZEROS(#p, 8) * PERM(#p, #k)
} */
void tested(unsigned char *p, int n)
{
#ifndef TWIN
  if (n == 0)
#endif
    p[3] = n;
}

/*@ spec fields(l) {
  requires: (l == #l) * (#l -> struct ln { #x; #y; #z }) * PERM(#l, #k) * (2 <=# #k)
  ensures: ZEROS(#l, 32) * PERM(#l, #k)
} */
void fields(struct ln *l)
{
  l->data = 0;
  l->more = 0;
#ifdef TWIN
  l->next = l;
#else
  l->next = 0;
#endif
}

/*@ spec first(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ARRAY(#p, char, #n, #xs) * PERM(#p, #k)
  ensures: ARRAY(#p, char, #n, #xs) * PERM(#p, #k)
} */
void first(unsigned char *p, unsigned long n) {}

/*@ spec zeros_lent(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) *
            ZEROS(#p, #n) * PERM(#p, #k) * (2 <=# #k)
  ensures: ZEROS(#p, #n) * PERM(#p, #k)
} */
void zeros_lent(unsigned char *p, unsigned long n)
{
#ifdef TWIN
  p[0] = 1;
#endif
  first(p, n);
}

/*@ spec undefs_lent(p) {
  requires: (p == #p) * UNDEFS(#p, 8) * PERM(#p, #k) * (2 <=# #k)
  ensures: UNDEFS(#p, 8) * PERM(#p, #k)
} */
void undefs_lent(unsigned char *p)
{
#ifdef TWIN
  p[5] = 0;
#endif
  first(p, 8);
}
