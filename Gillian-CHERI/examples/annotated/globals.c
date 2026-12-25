/* Global variables, each by its name. */
int count = 3;
const int limit = 5;
int *where;
struct pair {
  int a;
  int b;
} both;

/*@ spec bump() {
  requires: (count -g> int(#n)) * (#n <# 2147483647)
  ensures: (#m == (#n + 1)) * (count -g> int(#m)) * (ret == int(#m))
} */
int bump(void)
{
  count++;
#ifdef TWIN
  return count - 1;
#else
  return count;
#endif
}

/*@ spec below(x) {
  requires: (x == int(#x)) * (limit -g> int(#l)) * (#x <# #l)
  ensures: (ret == int(1))
} */
int below(int x)
{
#ifdef TWIN
  return x > limit;
#else
  return x < limit;
#endif
}

/*@ spec point(p) {
  requires: (p == #p) * (where -g> #old)
  ensures: (where -g> #p)
} */
void point(int *p)
{
#ifdef TWIN
  where = p + 1;
#else
  where = p;
#endif
}

/*@ spec set() {
  requires: (both -g> struct pair { #a; #b })
  ensures: (both -g> struct pair { #a; int(2) })
} */
void set(void)
{
#ifdef TWIN
  both.a = 2;
#else
  both.b = 2;
#endif
}
