/* -g> states a global's cell and its permission, at the level CompCert gives
   the global: Writable for g, Readable for the const k. */
int g;
const int k = 5;

/*@ spec set_g(v) {
  requires: (v == int(#v)) * (g -g> int(#old))
  ensures:  (g -g> int(#v))
} */
void set_g(int v) { g = v; }

/*@ spec get_g() {
  requires: (g -g> int(#v))
  ensures:  (g -g> int(#v)) * (ret == int(#v))
} */
int get_g(void) { return g; }

/*@ spec get_k() {
  requires: (k -g> int(5))
  ensures:  (k -g> int(5)) * (ret == int(5))
} */
int get_k(void) { return k; }
