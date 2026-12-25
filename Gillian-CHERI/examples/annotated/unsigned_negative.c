/* The value of unsigned.c, claimed to be the signed number that has the same bytes. No unsigned
   is negative, so the claim can never hold, and the engine refuses it before it runs the function. */

/*@ spec large(x) {
  requires: (x == int(4000000000))
  ensures: (ret == int(-294967296))
} */
unsigned large(unsigned x) { return x; }
