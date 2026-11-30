/* A load of a pointer through the argument, run by bi-abduction (act). Its fix
   offers a pointer or null, so the load has two results. Only the first raises
   the count that --bi-unroll bounds, so at the default of 1 only the null result
   goes on to give a specification, and at 2 both do. */
int k(int **p) {
  int *q = *p;
  return 0;
}
