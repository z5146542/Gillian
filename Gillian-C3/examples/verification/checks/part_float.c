/* Parts of a double, side by side, are the double, and a function is given a part of a float. */
/*@ spec load(p) {
  requires: (p == #p) * (#p == ptr(#a, 0)) * PART(#p, float, 0, 3, #v) *
            PART(#p p+ 3, float, 3, 8, #v) * PERM(#p, Freeable)
  ensures:  (ret == #v) * PERM(#p, Freeable)
} */
double load(double *p) { return *p; }

/*@ spec hold(s) {
  requires: (s == #s) * PART(#s, single, 1, 4, single(#x)) * PERM(#s, #k)
  ensures:  PART(#s, single, 1, 4, single(#x)) * PERM(#s, #k)
} */
void hold(char *s) {}

/*@ spec keep(p) {
  requires: (p == #p) * (#p -> single(#x)) * PERM(#p, Freeable)
  ensures:  (ret == single(#x)) * PERM(#p, Freeable)
} */
float keep(float *p) {
  hold((char *)p + 1);
  return *p;
}
