/* Loops with an invariant, over a range that the precondition does not limit. The
   invariant begins with the variables that the loop changes, and the logical variables
   that stand for another value in each round. */

/*@ spec up_to(n) {
  requires: (n == int(#n)) * (0 <=# #n)
  ensures: (ret == int(#n))
} */
int up_to(int n)
{
#ifdef TWIN2
  int i = -1;
#else
  int i = 0;
#endif
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n)");
  while (i < n)
    i++;
#ifdef TWIN
  return i + 1;
#else
  return i;
#endif
}

/*@ spec by_index(a, n) {
  requires: (a == #a) * (n == int(#n)) * (0 <=# #n) * ARRAY(#a, int, #n, #xs) * PERM(#a, 2)
  ensures: ARRAY(#a, int, #n, #ys) * PERM(#a, 2)
} */
void by_index(int *a, int n)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i, #zs]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n) * "
                  "ARRAY(#a, int, #n, #zs) * PERM(#a, 2)");
#if WAY == 1
  while (i <= n) {
#else
  while (i < n) {
#endif
    a[i] = 0;
    i++;
  }
}

/* The array is not empty: of an empty one nothing says that p + n stays in range. */
/*@ spec by_pointer(p, n) {
  requires: (p == #p) * (n == int(#n)) * (0 <# #n) * ARRAY(#p, char, #n, #xs) * PERM(#p, 2)
  ensures: ARRAY(#p, char, #n, #ys) * PERM(#p, 2)
} */
void by_pointer(char *p, int n)
{
  char *end = p + n;
  __builtin_annot("invariant: [[bind p, #i, #zs]] (p == #p p+ #i) * (0 <=# #i) * (#i <=# #n) * "
                  "(end == #p p+ #n) * ARRAY(#p, char, #n, #zs) * PERM(#p, 2)");
#if WAY == 1
  do {
    *p = 0;
    p++;
  } while (p != end);
#else
  while (p != end) {
    *p = 0;
    p++;
  }
#endif
}

/*@ spec kept(p) {
  requires: (p == #p) * (#p -> int(#a)) * PERM(#p, 2)
  ensures: (#p -> int(#a)) * PERM(#p, 2)
} */
void kept(int *p)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <=# 3) * "
                  "(#p -> int(#a)) * PERM(#p, 2)");
  while (i < 3) {
#ifdef TWIN2
    *p = 7;
#endif
    i++;
  }
}

/* The value of i is inside a predicate, and another one in each round. */
/*@ pred small(x) { (x == int(#n)) * (0 <=# #n) * (#n <=# 3) } */

/*@ spec hidden() {
  requires: emp
  ensures: (ret == int(3))
} */
int hidden(void)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i]] small(i)");
  while (i < 3)
    i++;
#ifdef TWIN
  return i + 2;
#else
  return i;
#endif
}

/* An array of the function, which is named by its address as in C. */
/*@ spec local_array() {
  requires: emp
  ensures: (ret == int(3))
} */
int local_array(void)
{
  int a[3];
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i, #zs]] (i == int(#i)) * (0 <=# #i) * (#i <=# 3) * "
                  "ARRAY(a, int, 3, #zs) * PERM(a, 3)");
#if WAY == 1
  while (i <= 3) {
#else
  while (i < 3) {
#endif
    a[i] = 0;
    i++;
  }
  return i;
}
