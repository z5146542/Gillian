/* The control for signed.c: the elements are read at the array's own chunk, and
   the same false specification fails. */

/*@ spec first(p) {
      requires: (p == #p) * ARRAY(#p, char, 4, #xs) * (len #xs == 4)
      ensures: ARRAY(#p, char, 4, #xs) * (ret == int(0))
    }
*/
int first(unsigned char *p) { return p[0]; }
