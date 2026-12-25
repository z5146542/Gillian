struct s { int a; };
/*@ pred nounfold some(p) { p -> struct s { int(#a) } } */
/*@ spec f(p) { requires: (p == #p) * some(#p) * PERM(#p, 1) ensures: (ret == int(#v)) * some(#p) } */
int f(struct s *p)
{
  __builtin_annot("unfold some(#p) [[bind #p: #a]]");
  return p->a;
}
