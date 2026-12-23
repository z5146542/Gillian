/* An ARRAY of char of symbolic count with no fact; the postcondition says its
   first element is a byte, which it may not be. The Rocq refutes first. */
/*@ spec first(a, n) {
  requires: (a == #a) * (n == long(#n)) * (0 <# #n) * ARRAY(#a, char, #n, #c) * PERM(#a, Readable)
  ensures:  ARRAY(#a, char, #n, #c) * PERM(#a, Readable) * (#c == [ #x ] @ #rest) * (0 <=# #x) * (#x <=# 255)
} */
int first(unsigned char *a, long n) { return 0; }
