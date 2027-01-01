/* A false specification that Gillian-C's memory verifies (../../README.md,
   "What it copies"): the array's elements are read at another chunk of the
   same size, int8signed for the int8unsigned that ARRAY(.., char, ..) states.
   run.c runs first on bytes that are 5. */

/*@ spec first(p) {
      requires: (p == #p) * ARRAY(#p, char, 4, #xs) * (len #xs == 4)
      ensures: ARRAY(#p, char, 4, #xs) * (ret == int(0))
    }
*/
int first(signed char *p) { return p[0]; }
