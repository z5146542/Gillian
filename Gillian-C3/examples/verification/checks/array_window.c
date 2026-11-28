/* ARRAY states that its offset is a multiple of its element's size and that its
   elements end at or below 2^64. An element of an int array at a symbolic offset
   and a symbolic index is then written and read back in place: its address
   neither wraps nor is misaligned. */

/*@ spec set_get(a, i, n) {
  requires: (a == #a) * (i == long(#i)) * (n == long(#n)) *
            (0 <=# #i) * (#i <# #n) *
            ARRAY(#a, int, #n, #c) * PERM(#a, 2)
  ensures:  ARRAY(#a, int, #n, #d) * PERM(#a, 2) * (ret == int(7))
} */
int set_get(int *a, long i, long n) {
  a[i] = 7;
  return a[i];
}
