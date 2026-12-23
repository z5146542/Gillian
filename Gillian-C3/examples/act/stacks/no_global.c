/* No global variable: act runs on the stack without permission levels. The
   load and the store through p miss their cell and nothing else. */
int incr(int *p) {
  int x = *p;
  *p = x + 1;
  return x;
}
