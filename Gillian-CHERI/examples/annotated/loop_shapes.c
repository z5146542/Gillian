/* Loops of each form, and the ways out of them, with an invariant each. */

/*@ spec by_for(n) {
  requires: (n == int(#n)) * (0 <=# #n) * (#n <=# 1000000)
  ensures: (ret == int(#r)) * (#r == #n + #n)
} */
int by_for(int n)
{
  int s = 0;
  __builtin_annot("invariant: [[bind i, s, #i, #s]] (i == int(#i)) * (s == int(#s)) * "
                  "(0 <=# #i) * (#i <=# #n) * (#s == #i + #i)");
  for (int i = 0; i < n; i++)
    s += 2;
#ifdef TWIN
  s++;
#endif
  return s;
}

/*@ spec by_do(n) {
  requires: (n == int(#n)) * (0 <# #n)
  ensures: (ret == int(#n))
} */
int by_do(int n)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <# #n)");
  do {
    i++;
  } while (i < n);
#ifdef TWIN
  i--;
#endif
  return i;
}

/*@ spec by_goto() {
  requires: emp
  ensures: (ret == int(5))
} */
int by_goto(void)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <# 5)");
again:
  i++;
#ifdef TWIN
  if (i < 4)
#else
  if (i < 5)
#endif
    goto again;
  return i;
}

/*@ spec by_break(n) {
  requires: (n == int(#n)) * (0 <=# #n)
  ensures: (ret == int(#n))
} */
int by_break(int n)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n)");
  while (1) {
#ifdef TWIN
    if (i >= n - 1)
#else
    if (i == n)
#endif
      break;
    switch (i) {
    case 4:
      i++;
      continue;
    default:
      i++;
    }
  }
  return i;
}

/* Each of the two loops has its own invariant, and the inner one is left in three ways. */
/*@ spec nested(n, m) {
  requires: (n == int(#n)) * (0 <=# #n) * (m == int(#m)) * (0 <=# #m)
  ensures: (ret == int(#n));
           (ret == int(-1)) * (7 <# #m);
           (ret == int(-2)) * (9 <# #m)
} */
int nested(int n, int m)
{
  int i = 0, j = 0;
  __builtin_annot("invariant: [[bind i, j, #i, #j]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n) * "
                  "(j == int(#j))");
  while (i < n) {
    j = 0;
    __builtin_annot("invariant: [[bind j, #k]] (j == int(#k)) * (0 <=# #k) * (#k <=# #m)");
    while (j < m) {
      if (j == 7)
        return -1;
      if (j == 9)
        goto out;
      j++;
    }
    i++;
  }
#ifdef TWIN
  return j;
#else
  return i;
#endif
out:
  return -2;
}

/* A loop in a function that another loop calls. The names are each function's own. */
/*@ spec called(n) {
  requires: (n == int(#n)) * (0 <=# #n)
  ensures: (ret == int(#n))
} */
int called(int n)
{
  int i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n)");
  while (i < n)
    i++;
  return i;
}

/*@ spec caller(m) {
  requires: (m == int(#m)) * (0 <=# #m)
  ensures: (ret == int(#m))
} */
int caller(int m)
{
  int k = 0;
  int r = m;
  __builtin_annot("invariant: [[bind k, r, #i]] (k == int(#i)) * (0 <=# #i) * (#i <=# 3) * "
                  "(r == int(#m))");
  while (k < 3) {
    r = called(m);
    k++;
  }
#ifdef TWIN
  return called(k);
#else
  return called(r);
#endif
}

/* A jump out of the inner loop to the end of the round, which stays in the outer one. */
/*@ spec next_round(n, m) {
  requires: (n == int(#n)) * (0 <=# #n) * (m == int(#m)) * (0 <=# #m)
  ensures: (ret == int(#n))
} */
int next_round(int n, int m)
{
  int i = 0, j = 0;
  __builtin_annot("invariant: [[bind i, j, #i, #j]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n) * "
                  "(j == int(#j))");
  while (i < n) {
    j = 0;
    __builtin_annot("invariant: [[bind j, #k]] (j == int(#k)) * (0 <=# #k) * (#k <=# #m)");
    while (j < m) {
      if (j == 7)
        goto next;
      j++;
    }
  next:
    i++;
  }
#ifdef TWIN
  return j;
#else
  return i;
#endif
}

/* A jump into a loop, which has no invariant: verify goes round it. */
/*@ spec entered_inside() {
  requires: emp
  ensures: (ret == int(3))
} */
int entered_inside(void)
{
  int i = 0;
  goto in;
  while (i < 3) {
  in:
    i++;
  }
#ifdef TWIN
  i += 2;
#endif
  return i;
}

/* The outer loop has an invariant, and the inner one has none and runs three times. */
/*@ spec outer(n) {
  requires: (n == int(#n)) * (0 <=# #n)
  ensures: (ret == int(3))
} */
int outer(int n)
{
  int j = 3;
  __builtin_annot("invariant: [[bind i, j, #i]] (i == int(#i)) * (0 <=# #i) * (#i <=# #n) * "
                  "(j == int(3))");
  for (int i = 0; i < n; i++)
    for (j = 0; j < 3; j++)
      ;
#ifdef TWIN
  j++;
#endif
  return j;
}
