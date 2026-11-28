#define GILLIAN(X) __builtin_annot(X)

/* A loop invariant that holds a predicate without parameters, P, beside a
   predicate with two definitions, Q. The loop does not touch g, so the
   invariant holds. Verification fails at the loop head: "Missing predicate
   P(), and couldn't fold it". Without Q(#n) in the invariant it succeeds. */

int g;

/*@ pred P() { (g -g> int(#v)) } */

/*@ pred Q(x) { (x == 0); (0 <# x) } */

/*@ spec f(n) {
  requires: (n == int(#n)) * (0 <=# #n) * P()
  ensures:  P()
} */
void f(int n) {
  int i = 0;
  GILLIAN("invariant: [[bind i, #i]] (i == int(#i)) * (0 <=# #i) * Q(#n) * P()");
  while (i < 3) {
    i++;
  }
}
