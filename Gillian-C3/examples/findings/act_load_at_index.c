/* Two loads through the argument, the second at an unknown index, run by
   bi-abduction (act). The second load misses on either side of the integer the
   first one fixed. At 9f4297c6 each miss is fixed in the state from before the
   load, without the side it was on, so each retry forks again and paths repeat;
   with the engine of this tree each retry starts from its own side, and none
   repeats. The anti-frame receives each fix with nothing the path knows, so it
   can take a side the path did otherwise: the precondition of such a
   specification contradicts its postcondition. */
int k(int *p, int i) {
  int a = *p;
  return p[i];
}
